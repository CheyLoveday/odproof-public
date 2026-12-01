"""Deterministic offline source snapshots and their strict, paired reader.

Only locally selected regular files are packaged. The caller must keep source
quiescent for a simultaneous-snapshot claim: the identity and content checks
below catch observed mutations but cannot prove no hostile concurrent mutation.
No candidate source is executed or imported.
"""

from __future__ import annotations

import hashlib
import os
import secrets
import stat
import sys
import tarfile
from contextlib import ExitStack
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import BinaryIO

from formal_code.config import (
    ProjectConfiguration,
    UnsupportedConfiguration,
    validate_configuration,
)

_BLOCK = 1024 * 1024
_EXCLUDED_ROOTS = frozenset({".git", ".lake", ".odproof"})
_METADATA = frozenset({"lakefile.toml", "lean-toolchain", "lake-manifest.json"})
_DIR_FLAGS = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
# Linux permits traversal through execute-only ancestors with O_PATH. The final
# selected directory still requires O_RDONLY; non-Linux platforms retain their
# original descriptor behavior when O_PATH is unavailable.
_SEARCH_DIR_FLAGS = (
    getattr(os, "O_PATH", os.O_RDONLY)
    | getattr(os, "O_DIRECTORY", 0)
    | getattr(os, "O_NOFOLLOW", 0)
)
_FILE_FLAGS = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)


class SnapshotError(ValueError):
    """The selected source, archive, or expected context is unsafe or changed."""


@dataclass(frozen=True, slots=True)
class SourceFile:
    path: str
    size: int
    sha256: str
    mode: int


@dataclass(frozen=True, slots=True)
class SourceSnapshot:
    archive_sha256: str
    files: tuple[SourceFile, ...]
    metadata_sha256: tuple[tuple[str, str], ...]


def _capabilities() -> None:
    if not (
        all(hasattr(os, flag) for flag in ("O_DIRECTORY", "O_NOFOLLOW", "O_NONBLOCK"))
        and os.open in os.supports_dir_fd
        and os.stat in os.supports_dir_fd
        and os.stat in os.supports_follow_symlinks
        and os.listdir in os.supports_fd
        and os.unlink in os.supports_dir_fd
        and os.rmdir in os.supports_dir_fd
        and os.mkdir in os.supports_dir_fd
        and os.link in os.supports_dir_fd
    ):
        raise SnapshotError("Required descriptor-relative file controls are unavailable")


def _absolute(path: Path) -> Path:
    if ".." in path.parts:
        raise SnapshotError("Parent components are unsupported in selected paths")
    absolute = Path(os.path.abspath(os.fspath(path)))
    if sys.platform == "darwin" and len(absolute.parts) >= 2:
        alias = absolute.parts[1]
        if alias in {"var", "tmp"}:
            try:
                root = os.lstat("/")
                private = os.lstat("/private")
                link = os.lstat(f"/{alias}")
                actual = os.readlink(f"/{alias}")
                target = os.lstat(f"/private/{alias}")
            except OSError as error:
                raise SnapshotError(f"Cannot verify macOS system alias /{alias}") from error

            def secure_parent(s: os.stat_result) -> bool:
                return stat.S_ISDIR(s.st_mode) and s.st_uid == 0 and not s.st_mode & 0o022

            if not (
                secure_parent(root)
                and secure_parent(private)
                and stat.S_ISLNK(link.st_mode)
                and link.st_uid == 0
                and actual == f"private/{alias}"
                and stat.S_ISDIR(target.st_mode)
                and target.st_uid == 0
                and (secure_parent(target) or (alias == "tmp" and target.st_mode & stat.S_ISVTX))
            ):
                raise SnapshotError(f"Unexpected macOS system alias /{alias}")
            absolute = Path("/private", alias, *absolute.parts[2:])
    return absolute


def _identity(value: os.stat_result) -> tuple[int, ...]:
    return (
        value.st_dev,
        value.st_ino,
        value.st_mode,
        value.st_nlink,
        value.st_size,
        value.st_mtime_ns,
        value.st_ctime_ns,
    )


def _path(name: str) -> tuple[str, ...]:
    if (
        not name
        or "\\" in name
        or "\x00" in name
        or name.startswith("/")
        or any(part in ("", ".", "..") for part in name.split("/"))
    ):
        raise SnapshotError(f"Unsafe source path: {name!r}")
    try:
        name.encode("utf-8", "strict")
    except UnicodeError as error:
        raise SnapshotError("Source path is not valid Unicode") from error
    return tuple(name.split("/"))


def _open_directory(path: Path) -> int:
    """Open every absolute-path component without following a symbolic link."""
    absolute = _absolute(path)
    parts = absolute.parts[1:]
    fd = os.open("/", _SEARCH_DIR_FLAGS if parts else _DIR_FLAGS)
    try:
        for index, part in enumerate(parts):
            _path(part)
            flags = _DIR_FLAGS if index == len(parts) - 1 else _SEARCH_DIR_FLAGS
            child = os.open(part, flags, dir_fd=fd)
            os.close(fd)
            fd = child
        return fd
    except BaseException:
        os.close(fd)
        raise


def _open_beneath(root_fd: int, path: str, *, directory: bool = False) -> int:
    parts = _path(path)
    fd = os.dup(root_fd)
    try:
        for part in parts[:-1]:
            child = os.open(part, _DIR_FLAGS, dir_fd=fd)
            os.close(fd)
            fd = child
        result = os.open(parts[-1], _DIR_FLAGS if directory else _FILE_FLAGS, dir_fd=fd)
        return result
    finally:
        os.close(fd)


def _directory_identity(value: os.stat_result) -> tuple[int, ...]:
    # Adding unrelated data changes directory timestamps, not selected inputs.
    return value.st_dev, value.st_ino, value.st_mode


def _inventory(
    root_fd: int,
    configuration: ProjectConfiguration,
    auxiliary_files: tuple[str, ...],
) -> tuple[dict[str, tuple[int, ...]], dict[str, tuple[int, ...]]]:
    """Observe metadata, library-owned Lean files and explicitly selected auxiliaries."""
    files: dict[str, tuple[int, ...]] = {}
    directories: dict[str, tuple[int, ...]] = {"": _directory_identity(os.fstat(root_fd))}

    def add_file(path: str, *, missing_ok: bool = False) -> None:
        try:
            fd = _open_beneath(root_fd, path)
        except FileNotFoundError:
            if missing_ok:
                return
            raise
        try:
            value = os.fstat(fd)
            if not stat.S_ISREG(value.st_mode) or value.st_nlink != 1:
                raise SnapshotError(f"Unsupported selected file type or hard link: {path}")
            files[path] = _identity(value)
        finally:
            os.close(fd)

    def walk(fd: int, prefix: str) -> None:
        for name in sorted(os.listdir(fd)):
            if name in _EXCLUDED_ROOTS:
                continue
            rel = f"{prefix}/{name}"
            if name.endswith(".lean"):
                add_file(rel)
                continue
            value = os.stat(name, dir_fd=fd, follow_symlinks=False)
            if stat.S_ISLNK(value.st_mode):
                raise SnapshotError(f"Linked selected module directory: {rel}")
            if stat.S_ISDIR(value.st_mode):
                _path(rel)
                child = os.open(name, _DIR_FLAGS, dir_fd=fd)
                try:
                    if _directory_identity(os.fstat(child)) != _directory_identity(value):
                        raise SnapshotError(f"Directory changed: {rel}")
                    directories[rel] = _directory_identity(value)
                    walk(child, rel)
                finally:
                    os.close(child)

    for name in sorted(_METADATA):
        add_file(name, missing_ok=True)
    # Executable configuration is unsupported even though it is never packaged.
    try:
        os.stat("lakefile.lean", dir_fd=root_fd, follow_symlinks=False)
    except FileNotFoundError:
        pass
    else:
        raise SnapshotError("Executable lakefile.lean is unsupported")
    for path in sorted(_selected_roots(configuration)):
        add_file(path, missing_ok=True)
        stem = path[:-5]
        try:
            fd = _open_beneath(root_fd, stem)
        except FileNotFoundError:
            continue
        try:
            value = os.fstat(fd)
            if stat.S_ISDIR(value.st_mode):
                directories[stem] = _directory_identity(value)
                walk(fd, stem)
        finally:
            os.close(fd)
    for path in auxiliary_files:
        add_file(path)
    return files, directories


def _digest(file: BinaryIO, expected_size: int) -> str:
    digest = hashlib.sha256()
    remaining = expected_size
    while remaining:
        chunk = file.read(min(_BLOCK, remaining))
        if not chunk:
            raise SnapshotError("Archive shortened while hashing")
        if len(chunk) > remaining:
            raise SnapshotError("Archive grew while hashing")
        digest.update(chunk)
        remaining -= len(chunk)
    if file.read(1):
        raise SnapshotError("Archive grew while hashing")
    return digest.hexdigest()


class _HashingReader:
    def __init__(self, file: BinaryIO) -> None:
        self.file = file
        self.digest = hashlib.sha256()

    def read(self, size: int = -1) -> bytes:
        data = self.file.read(size)
        self.digest.update(data)
        return data


def _valid_digest(value: object) -> bool:
    return (
        isinstance(value, str) and len(value) == 64 and all(c in "0123456789abcdef" for c in value)
    )


def _validate_expected(metadata: tuple[tuple[str, str], ...]) -> dict[str, str]:
    result = dict(metadata)
    if (
        len(result) != len(metadata)
        or not {"lakefile.toml", "lean-toolchain"}.issubset(result)
        or not set(result).issubset(_METADATA)
        or not all(_valid_digest(digest) for digest in result.values())
    ):
        raise SnapshotError("Invalid independently selected metadata identities")
    return result


def _selected_roots(configuration: ProjectConfiguration) -> set[str]:
    roots = {
        PurePosixPath(library.source_dir, *module.split(".")).with_suffix(".lean").as_posix()
        for library in configuration.libraries
        for module in library.roots
    }
    for root in roots:
        _path(root)
    return roots


def snapshot_project(
    project: Path,
    output: Path,
    *,
    configuration: ProjectConfiguration,
    auxiliary_files: tuple[str, ...] = (),
) -> SourceSnapshot:
    """Stream a selected project to a new PAX tar and bind selected metadata.

    Select bound metadata and library root namespaces; other auxiliary paths
    require explicit selection and enter the same bound membership manifest.
    Output must not exist or reside in the source tree. No source is executed.
    """
    _capabilities()
    try:
        validate_configuration(configuration)
    except UnsupportedConfiguration as error:
        raise SnapshotError("Selected configuration differs from its metadata") from error
    expected = _validate_expected(configuration.metadata_sha256)
    roots = _selected_roots(configuration)
    namespace_only_roots = set(configuration.namespace_only_roots)
    if not namespace_only_roots.issubset(roots):
        raise SnapshotError("Namespace-only root was not declared")
    if type(auxiliary_files) is not tuple or any(type(p) is not str for p in auxiliary_files):
        raise SnapshotError("Auxiliary files must be an explicit tuple of relative paths")
    if len(set(auxiliary_files)) != len(auxiliary_files):
        raise SnapshotError("Duplicate auxiliary file selection")
    for path in auxiliary_files:
        if any(part in _EXCLUDED_ROOTS for part in _path(path)) or path == "lakefile.lean":
            raise SnapshotError(f"Unsupported auxiliary path: {path}")
    source, destination = _absolute(project), _absolute(output)
    if os.path.commonpath((source, destination)) == str(source):
        raise SnapshotError("Archive output must be outside the project")
    source_fd = parent_fd = temp_fd = None
    temp_name = f".odproof-{secrets.token_hex(16)}.tmp"
    try:
        source_fd = _open_directory(source)
        parent_fd = _open_directory(destination.parent)
        before, dirs_before = _inventory(source_fd, configuration, auxiliary_files)
        missing_files = roots - namespace_only_roots - before.keys()
        empty_namespaces = {
            path
            for path in namespace_only_roots
            if not any(
                member.startswith(path[:-5] + "/") and member.endswith(".lean") for member in before
            )
        }
        missing_roots = missing_files | empty_namespaces
        if missing_roots:
            raise SnapshotError(
                f"Selected source roots missing: {', '.join(sorted(missing_roots))}"
            )
        if namespace_only_roots.intersection(before):
            raise SnapshotError("Namespace-only root file appeared after discovery")
        if "lakefile.lean" in before:
            raise SnapshotError("Executable lakefile.lean is unsupported")
        if set(before).intersection(_METADATA) != set(expected):
            raise SnapshotError("Selected configuration metadata membership changed")
        temp_fd = os.open(
            temp_name, os.O_RDWR | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600, dir_fd=parent_fd
        )
        records = []
        with os.fdopen(temp_fd, "w+b") as output_file:
            temp_fd = None
            with tarfile.open(fileobj=output_file, mode="w|", format=tarfile.PAX_FORMAT) as archive:
                for name in sorted(before):
                    file_fd = _open_beneath(source_fd, name)
                    with os.fdopen(file_fd, "rb") as source_file:
                        initial = os.fstat(source_file.fileno())
                        if _identity(initial) != before[name]:
                            raise SnapshotError(f"Source changed before reading: {name}")
                        mode = 0o755 if initial.st_mode & 0o111 else 0o644
                        item = tarfile.TarInfo(name)
                        item.size = initial.st_size
                        item.mode = mode
                        item.uid = item.gid = item.mtime = 0
                        item.uname = item.gname = ""
                        reader = _HashingReader(source_file)
                        archive.addfile(item, reader)
                        if _identity(os.fstat(source_file.fileno())) != before[name]:
                            raise SnapshotError(f"Source changed while reading: {name}")
                        records.append(
                            SourceFile(name, initial.st_size, reader.digest.hexdigest(), mode)
                        )
            output_file.flush()
            os.fsync(output_file.fileno())
            archive_identity = _identity(os.fstat(output_file.fileno()))
            output_file.seek(0)
            archive_hash = _digest(output_file, archive_identity[4])
            if _identity(os.fstat(output_file.fileno())) != archive_identity:
                raise SnapshotError("Archive changed while hashing")
        after, dirs_after = _inventory(source_fd, configuration, auxiliary_files)
        if before != after or dirs_before != dirs_after:
            raise SnapshotError("Source membership or identity changed while snapshotting")
        reopened = _open_directory(source)
        try:
            if _directory_identity(os.fstat(reopened)) != dirs_before[""]:
                raise SnapshotError("Project root changed while snapshotting")
        finally:
            os.close(reopened)
        metadata_found = {
            record.path: record.sha256 for record in records if record.path in _METADATA
        }
        if metadata_found != expected:
            raise SnapshotError("Selected configuration metadata changed during snapshot")
        os.link(
            temp_name,
            destination.name,
            src_dir_fd=parent_fd,
            dst_dir_fd=parent_fd,
            follow_symlinks=False,
        )
        return SourceSnapshot(archive_hash, tuple(records), tuple(sorted(expected.items())))
    except SnapshotError:
        raise
    except (OSError, tarfile.TarError) as error:
        raise SnapshotError(f"Could not safely snapshot source: {error}") from error
    finally:
        if temp_fd is not None:
            os.close(temp_fd)
        if parent_fd is not None:
            try:
                os.unlink(temp_name, dir_fd=parent_fd)
            except FileNotFoundError:
                pass
            os.close(parent_fd)
        if source_fd is not None:
            os.close(source_fd)


def _checked_records(expected: SourceSnapshot) -> dict[str, SourceFile]:
    if not isinstance(expected, SourceSnapshot) or not _valid_digest(expected.archive_sha256):
        raise SnapshotError("Invalid expected archive identity")
    metadata = _validate_expected(expected.metadata_sha256)
    records: dict[str, SourceFile] = {}
    for item in expected.files:
        if (
            not isinstance(item, SourceFile)
            or type(item.path) is not str
            or type(item.size) is not int
            or item.size < 0
            or type(item.mode) is not int
            or item.mode not in (0o644, 0o755)
            or not _valid_digest(item.sha256)
        ):
            raise SnapshotError("Invalid expected source record")
        parts = _path(item.path)
        if any(part in _EXCLUDED_ROOTS for part in parts) or item.path == "lakefile.lean":
            raise SnapshotError("Unsupported path in expected source record")
        if item.path in records:
            raise SnapshotError("Duplicate expected source record")
        records[item.path] = item
    if {name: records[name].sha256 for name in records.keys() & _METADATA} != metadata:
        raise SnapshotError("Expected configuration binding does not match source records")
    return records


def _output_file(root_fd: int, name: str, mode: int) -> int:
    parts = _path(name)
    fd = os.dup(root_fd)
    try:
        for part in parts[:-1]:
            try:
                os.mkdir(part, 0o700, dir_fd=fd)
            except FileExistsError:
                pass
            child = os.open(part, _DIR_FLAGS, dir_fd=fd)
            os.close(fd)
            fd = child
        result = os.open(
            parts[-1], os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode, dir_fd=fd
        )
        try:
            os.fchmod(result, mode)
            return result
        except BaseException:
            os.close(result)
            raise
    finally:
        os.close(fd)


def _clear_directory(fd: int) -> None:
    for name in os.listdir(fd):
        value = os.stat(name, dir_fd=fd, follow_symlinks=False)
        if stat.S_ISDIR(value.st_mode):
            child = os.open(name, _DIR_FLAGS, dir_fd=fd)
            try:
                _clear_directory(child)
            finally:
                os.close(child)
            os.rmdir(name, dir_fd=fd)
        else:
            os.unlink(name, dir_fd=fd)


def _verify_archive_members(
    archive_file: BinaryIO, records: dict[str, SourceFile], destination_fd: int | None
) -> None:
    """Check a previously hashed archive, optionally copying into a private root."""
    try:
        archive_file.seek(0)
        seen: set[str] = set()
        with tarfile.open(fileobj=archive_file, mode="r|") as stream:
            for member in stream:
                name = member.name
                _path(name)
                record = records.get(name)
                if (
                    record is None
                    or name in seen
                    or member.type != tarfile.REGTYPE
                    or member.sparse is not None
                    or not set(member.pax_headers).issubset({"path", "size"})
                    or member.size != record.size
                    or member.mode != record.mode
                    or member.uid != 0
                    or member.gid != 0
                    or member.mtime != 0
                    or member.uname != ""
                    or member.gname != ""
                ):
                    raise SnapshotError(f"Unexpected archive member: {name!r}")
                data = stream.extractfile(member)
                if data is None:
                    raise SnapshotError(f"Missing archive member data: {name!r}")
                digest = hashlib.sha256()
                count = 0
                with data, ExitStack() as stack:
                    output_file = (
                        stack.enter_context(
                            os.fdopen(_output_file(destination_fd, name, record.mode), "wb")
                        )
                        if destination_fd is not None
                        else None
                    )
                    while chunk := data.read(_BLOCK):
                        count += len(chunk)
                        digest.update(chunk)
                        if output_file is not None:
                            output_file.write(chunk)
                if count != record.size or digest.hexdigest() != record.sha256:
                    raise SnapshotError(f"Archive member bytes do not match: {name!r}")
                seen.add(name)
        if seen != set(records):
            raise SnapshotError("Archive membership is incomplete")
    except SnapshotError:
        raise
    except ValueError as error:
        raise SnapshotError("Malformed source archive") from error


def extract_snapshot(archive_path: Path, destination: Path, *, expected: SourceSnapshot) -> None:
    """Read only the selected own-format tar into a new private destination.

    The archive hash is checked before parsing; expected identities come from
    the independent snapshot/request context, not the archive. The caller must
    keep the archive and destination parent private and quiescent. A successful
    return, not the existence of a destination during extraction, means done.
    """
    _capabilities()
    records = _checked_records(expected)
    archive = _absolute(archive_path)
    target = _absolute(destination)
    _path(target.name)
    archive_parent = target_parent = archive_fd = target_fd = None
    created = complete = False
    target_identity: tuple[int, ...] | None = None
    try:
        archive_parent = _open_directory(archive.parent)
        target_parent = _open_directory(target.parent)
        archive_fd = os.open(archive.name, _FILE_FLAGS, dir_fd=archive_parent)
        with os.fdopen(archive_fd, "rb") as source_file:
            archive_fd = None
            before = os.fstat(source_file.fileno())
            if not stat.S_ISREG(before.st_mode) or before.st_nlink != 1:
                raise SnapshotError("Archive is not a private regular file")
            if _digest(source_file, before.st_size) != expected.archive_sha256:
                raise SnapshotError("Archive digest does not match selected snapshot")
            if _identity(os.fstat(source_file.fileno())) != _identity(before):
                raise SnapshotError("Archive changed while hashing")
            os.mkdir(target.name, 0o700, dir_fd=target_parent)
            created = True
            target_identity = _identity(
                os.stat(target.name, dir_fd=target_parent, follow_symlinks=False)
            )
            target_fd = os.open(target.name, _DIR_FLAGS, dir_fd=target_parent)
            if _identity(os.fstat(target_fd)) != target_identity:
                raise SnapshotError("Extraction destination changed before opening")
            _verify_archive_members(source_file, records, target_fd)
            current = os.stat(archive.name, dir_fd=archive_parent, follow_symlinks=False)
            if _identity(before) != _identity(os.fstat(source_file.fileno())) or _identity(
                before
            ) != _identity(current):
                raise SnapshotError("Archive changed during extraction")
            current_target = os.stat(target.name, dir_fd=target_parent, follow_symlinks=False)
            if (current_target.st_dev, current_target.st_ino) != (
                target_identity[0],
                target_identity[1],
            ):
                raise SnapshotError("Extraction destination changed")
            complete = True
    except SnapshotError:
        raise
    except (OSError, tarfile.TarError, EOFError) as error:
        raise SnapshotError(f"Could not safely extract source: {error}") from error
    finally:
        if target_fd is not None:
            if not complete:
                _clear_directory(target_fd)
            os.close(target_fd)
        if created and not complete and target_parent is not None and target_identity is not None:
            current = os.stat(target.name, dir_fd=target_parent, follow_symlinks=False)
            if (current.st_dev, current.st_ino) == (target_identity[0], target_identity[1]):
                os.rmdir(target.name, dir_fd=target_parent)
        if archive_fd is not None:
            os.close(archive_fd)
        if archive_parent is not None:
            os.close(archive_parent)
        if target_parent is not None:
            os.close(target_parent)
