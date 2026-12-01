"""Synthetic local evidence matching, without execution or producer authentication.

ExpectedContext is selected independently by the trusted caller; neither the
manifest nor any artifact supplies its own expectations. A match only says this
owned fixture agrees with that context and the actual file bytes. It is not a
Lean/checker result, an authenticated hosted receipt, or mathematical evidence.
The caller must keep inputs and expected context private and quiescent while
checking; opened-file identity checks detect observed changes but cannot prove
against every hostile concurrent writer.
"""

from __future__ import annotations

import hashlib
import json
import os
import stat
import tarfile
from collections.abc import Iterator
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import BinaryIO, cast

from formal_code import source
from formal_code.config import (
    ProjectConfiguration,
    UnsupportedConfiguration,
    validate_configuration,
)
from formal_code.source import SourceSnapshot

_BLOCK = 1024 * 1024
# This limit applies only to the closed synthetic observation control record.
# It is not a source, archive, inventory, or export size allowance.
OBSERVATION_MAX_BYTES = 1024 * 1024


class EvidenceError(ValueError):
    """Synthetic evidence is unsafe, incomplete, changed, or mismatched."""


class FixtureValidation(Enum):
    """Deliberately not a verification or authenticated-acquisition verdict."""

    MATCH = "SYNTHETIC_FIXTURE_MATCH"


@dataclass(frozen=True, slots=True)
class ExpectedContext:
    """The separately selected, trusted expectations; never candidate supplied.

    A scope digest represents separately selected comparison inputs, not a claim
    that they were reviewed mathematically. None selects proof-only scope.
    """

    snapshot: SourceSnapshot
    configuration: ProjectConfiguration
    tool_sha256: str
    argv: tuple[str, ...]
    comparison_scope_sha256: str | None = None


def source_manifest_chunks(snapshot: SourceSnapshot) -> Iterator[bytes]:
    """Encode the bound membership a row at a time, without a second inventory."""
    try:
        source._checked_records(snapshot)
    except (source.SnapshotError, TypeError, ValueError) as error:
        raise EvidenceError("Invalid selected source snapshot") from error

    def encode(value: object) -> bytes:
        return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode(
            "utf-8"
        )

    yield b'{"archive_sha256":'
    yield encode(snapshot.archive_sha256)
    yield b',"files":['
    for index, item in enumerate(snapshot.files):
        if index:
            yield b","
        yield encode(
            {"path": item.path, "size": item.size, "sha256": item.sha256, "mode": item.mode}
        )
    yield b'],"metadata_sha256":'
    yield encode(snapshot.metadata_sha256)
    yield b"}\n"


def _source_manifest_digest(snapshot: SourceSnapshot) -> str:
    digest = hashlib.sha256()
    for chunk in source_manifest_chunks(snapshot):
        digest.update(chunk)
    return digest.hexdigest()


def _context(expected: ExpectedContext) -> dict[str, object]:
    if type(expected) is not ExpectedContext:
        raise EvidenceError("An independently selected expected context is required")
    if type(expected.configuration) is not ProjectConfiguration:
        raise EvidenceError("Invalid independently selected project configuration")
    if type(expected.snapshot) is not SourceSnapshot:
        raise EvidenceError("Invalid independently selected source snapshot")
    selected = expected.configuration
    try:
        validate_configuration(selected)
        records = source._checked_records(expected.snapshot)
        roots = source._selected_roots(selected)
    except (UnsupportedConfiguration, source.SnapshotError, TypeError, ValueError) as error:
        raise EvidenceError("Selected configuration or snapshot is invalid") from error
    if roots - records.keys():
        raise EvidenceError("Selected source roots missing from snapshot")
    del records
    if dict(expected.snapshot.metadata_sha256) != dict(selected.metadata_sha256):
        raise EvidenceError("Snapshot and selected configuration metadata differ")
    if not source._valid_digest(expected.tool_sha256):
        raise EvidenceError("Invalid selected tool identity")
    if (
        type(expected.argv) is not tuple
        or not expected.argv
        or any(type(arg) is not str or not arg or "\x00" in arg for arg in expected.argv)
    ):
        raise EvidenceError("Invalid selected command")
    try:
        for arg in expected.argv:
            arg.encode("utf-8", "strict")
    except UnicodeEncodeError as error:
        raise EvidenceError("Selected command must be valid UTF-8") from error
    if expected.comparison_scope_sha256 is not None and not source._valid_digest(
        expected.comparison_scope_sha256
    ):
        raise EvidenceError("Invalid selected comparison scope")
    options: list[dict[str, object]] = []
    names: set[str] = set()
    kinds = {"bool": bool, "int": int, "str": str}
    for option in selected.options:
        if (
            type(option.name) is not str
            or not option.name
            or option.name in names
            or option.kind not in kinds
            or type(option.value) is not kinds[option.kind]
        ):
            raise EvidenceError("Invalid selected typed option")
        names.add(option.name)
        options.append({"name": option.name, "kind": option.kind, "value": option.value})
    return {
        "kind": "SYNTHETIC_LOCAL_OBSERVATION",
        "source_archive_sha256": expected.snapshot.archive_sha256,
        "source_manifest_sha256": _source_manifest_digest(expected.snapshot),
        "tool_sha256": expected.tool_sha256,
        "argv": list(expected.argv),
        "comparison_scope_sha256": expected.comparison_scope_sha256,
        "options": options,
        "checker_policy": "PARANOID_ALL",
        "dependency_policy": "DEPENDENCY_COMPLETE",
    }


def _same_typed(actual: object, expected: object) -> bool:
    if type(actual) is not type(expected):
        return False
    if type(expected) is dict:
        a, e = cast(dict[str, object], actual), cast(dict[str, object], expected)
        return a.keys() == e.keys() and all(_same_typed(a[key], e[key]) for key in e)
    if type(expected) is list:
        a_list, e_list = cast(list[object], actual), cast(list[object], expected)
        return len(a_list) == len(e_list) and all(
            _same_typed(a, e) for a, e in zip(a_list, e_list, strict=True)
        )
    return actual == expected


def _pairs(rows: list[tuple[str, object]]) -> dict[str, object]:
    value: dict[str, object] = {}
    for name, item in rows:
        if name in value:
            raise EvidenceError("Duplicate observation key")
        value[name] = item
    return value


def _reject_constant(value: str) -> object:
    raise EvidenceError(f"Invalid observation number: {value}")


def _read_artifact(
    path: Path,
    *,
    observation: bool,
    snapshot: SourceSnapshot | None = None,
    destination: BinaryIO | None = None,
    expected_size: int | None = None,
    max_size: int | None = None,
) -> tuple[int, str, tuple[int, ...], bytes]:
    """Stream bytes from a no-follow regular file and check its opened identity."""
    parent_fd = file_fd = None
    try:
        absolute = source._absolute(path)
        source._path(absolute.name)
        parent_fd = source._open_directory(absolute.parent)
        parent = os.fstat(parent_fd)
        file_fd = os.open(absolute.name, source._FILE_FLAGS, dir_fd=parent_fd)
        before = os.fstat(file_fd)
        if not stat.S_ISREG(before.st_mode) or before.st_nlink != 1:
            raise EvidenceError("Artifact is not an unlinked regular file")
        if expected_size is not None and before.st_size != expected_size:
            raise EvidenceError("Artifact size differs from the retained identity")
        if max_size is not None and before.st_size > max_size:
            raise EvidenceError("Artifact exceeds the selected byte allowance")
        if observation and before.st_size > OBSERVATION_MAX_BYTES:
            raise EvidenceError("Synthetic observation exceeds its control-record limit")
        digest = hashlib.sha256()
        count = 0
        small = bytearray()
        remaining = before.st_size
        while remaining:
            chunk = os.read(file_fd, min(_BLOCK, remaining))
            if not chunk:
                break
            count += len(chunk)
            remaining -= len(chunk)
            if observation and count > OBSERVATION_MAX_BYTES:
                raise EvidenceError("Synthetic observation exceeds its control-record limit")
            digest.update(chunk)
            if destination is not None:
                destination.write(chunk)
            if observation:
                small.extend(chunk)
        if os.read(file_fd, 1):
            raise EvidenceError("Artifact grew while reading")
        if count != before.st_size or source._identity(before) != source._identity(
            os.fstat(file_fd)
        ):
            raise EvidenceError("Artifact changed while reading")
        if snapshot is not None:
            if digest.hexdigest() != snapshot.archive_sha256:
                raise EvidenceError("Source archive differs from selected snapshot")
            os.lseek(file_fd, 0, os.SEEK_SET)
            with os.fdopen(os.dup(file_fd), "rb") as archive_file:
                source._verify_archive_members(
                    archive_file, source._checked_records(snapshot), None
                )
        current = os.stat(absolute.name, dir_fd=parent_fd, follow_symlinks=False)
        reopened = source._open_directory(absolute.parent)
        try:
            current_parent = os.fstat(reopened)
            if (parent.st_dev, parent.st_ino) != (current_parent.st_dev, current_parent.st_ino):
                raise EvidenceError("Artifact parent changed while reading")
        finally:
            os.close(reopened)
        if (
            count != before.st_size
            or source._identity(before) != source._identity(os.fstat(file_fd))
            or source._identity(before) != source._identity(current)
        ):
            raise EvidenceError("Artifact changed while reading")
        return count, digest.hexdigest(), source._identity(before), bytes(small)
    except EvidenceError:
        raise
    except (OSError, source.SnapshotError, tarfile.TarError, EOFError, RecursionError) as error:
        raise EvidenceError(f"Cannot safely read artifact: {error}") from error
    finally:
        if file_fd is not None:
            os.close(file_fd)
        if parent_fd is not None:
            os.close(parent_fd)


def validate_fixture(
    *,
    expected: ExpectedContext,
    manifest: object,
    artifacts: tuple[tuple[str, Path], ...],
) -> FixtureValidation:
    """Match fixed fixture roles and actual bytes against independently selected inputs.

    ``manifest`` and ``artifacts`` are untrusted fixture producer inputs; expected
    context must come from a separate trusted selection. Only the closed synthetic
    observation is parsed, under its explicit small control-record limit. Bulk
    artifact bytes are hashed in chunks and are never returned or loaded in full.
    """
    try:
        source._capabilities()
    except source.SnapshotError as error:
        raise EvidenceError("Required safe file-opening controls unavailable") from error
    expected_observation = _context(expected)
    roles = {"source_archive", "source_manifest", "observation"}
    if expected.comparison_scope_sha256 is not None:
        roles.add("comparison_scope")
    if type(artifacts) is not tuple:
        raise EvidenceError("Artifact roles must be explicitly selected")
    paths: dict[str, Path] = {}
    for artifact_row in artifacts:
        if type(artifact_row) is not tuple or len(artifact_row) != 2:
            raise EvidenceError("Invalid artifact role")
        name, path = artifact_row
        if type(name) is not str or name in paths or not isinstance(path, Path):
            raise EvidenceError("Duplicate or invalid artifact role")
        paths[name] = path
    if set(paths) != roles:
        raise EvidenceError("Incomplete or unexpected artifact roles")
    if type(manifest) is not dict or set(manifest) != {"artifacts"}:
        raise EvidenceError("Closed artifact manifest required")
    rows = cast(dict[str, object], manifest)["artifacts"]
    if type(rows) is not list:
        raise EvidenceError("Artifact manifest entries must be a list")
    entries: dict[str, tuple[int, str]] = {}
    for raw in cast(list[object], rows):
        if type(raw) is not dict or set(raw) != {"role", "size", "sha256"}:
            raise EvidenceError("Invalid artifact manifest entry")
        manifest_row = cast(dict[str, object], raw)
        role, declared_size, declared_digest = (
            manifest_row["role"],
            manifest_row["size"],
            manifest_row["sha256"],
        )
        if (
            type(role) is not str
            or role in entries
            or type(declared_size) is not int
            or declared_size < 0
            or not source._valid_digest(declared_digest)
        ):
            raise EvidenceError("Duplicate or invalid artifact manifest entry")
        entries[role] = (declared_size, cast(str, declared_digest))
    if set(entries) != roles:
        raise EvidenceError("Incomplete or unexpected manifest roles")
    seen: set[tuple[int, int]] = set()
    identities: dict[str, tuple[int, ...]] = {}
    observation = b""
    for role in sorted(roles):
        size, digest, identity, control = _read_artifact(
            paths[role],
            observation=role == "observation",
            snapshot=expected.snapshot if role == "source_archive" else None,
        )
        if (identity[0], identity[1]) in seen:
            raise EvidenceError("Artifact roles must have distinct file identities")
        seen.add((identity[0], identity[1]))
        identities[role] = identity
        if entries[role] != (size, digest):
            raise EvidenceError(f"Artifact bytes do not match manifest: {role}")
        if role == "source_archive" and digest != expected.snapshot.archive_sha256:
            raise EvidenceError("Source archive differs from selected snapshot")
        if role == "source_manifest" and digest != expected_observation["source_manifest_sha256"]:
            raise EvidenceError("Source manifest differs from selected snapshot")
        if role == "comparison_scope" and digest != expected.comparison_scope_sha256:
            raise EvidenceError("Comparison scope differs from selected scope")
        if role == "observation":
            observation = control
    for role in sorted(roles):
        path = source._absolute(paths[role])
        fd = None
        try:
            fd = source._open_directory(path.parent)
            current = os.stat(path.name, dir_fd=fd, follow_symlinks=False)
            if source._identity(current) != identities[role]:
                raise EvidenceError(f"Artifact changed during validation: {role}")
        except OSError as error:
            raise EvidenceError(f"Cannot recheck artifact: {role}") from error
        finally:
            if fd is not None:
                os.close(fd)
    try:
        value = json.loads(
            observation.decode("utf-8"), object_pairs_hook=_pairs, parse_constant=_reject_constant
        )
    except (UnicodeError, ValueError, RecursionError) as error:
        raise EvidenceError("Invalid synthetic observation") from error
    if not _same_typed(value, expected_observation):
        raise EvidenceError("Synthetic observation differs from selected context")
    return FixtureValidation.MATCH
