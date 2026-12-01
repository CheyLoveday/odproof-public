"""Read-only validation and exact identity of a prepared Lean dependency closure."""

from __future__ import annotations

import hashlib
import json
import os
import re
import stat
import subprocess
from dataclasses import dataclass
from pathlib import Path

from formal_code.config import Dependency


class EnvironmentError(RuntimeError):
    """The selected prepared dependency environment is absent or incompatible."""


@dataclass(frozen=True, slots=True)
class PreparedPackage:
    name: str
    path: Path
    revision: str
    build_library: Path
    files: tuple[tuple[str, int, str], ...]
    lake_origin: str | None = None

    @property
    def build_root(self) -> Path:
        return self.build_library.parents[1]


@dataclass(frozen=True, slots=True)
class PreparedEnvironment:
    path: Path
    toolchain: str
    packages: tuple[PreparedPackage, ...]
    digest: str

    @property
    def build_libraries(self) -> tuple[str, ...]:
        return tuple(str(package.build_library) for package in self.packages)


def _protected_root(path: Path) -> Path:
    try:
        root = path.resolve(strict=True)
        value = root.stat()
    except OSError as error:
        raise EnvironmentError(f"Prepared environment is unavailable: {path}") from error
    if not stat.S_ISDIR(value.st_mode) or value.st_mode & 0o022:
        raise EnvironmentError(
            "Prepared environment must be a root/supervisor-owned read-only directory"
        )
    return root


def _git(path: Path, *args: str) -> bytes:
    env = {"GIT_CONFIG_NOSYSTEM": "1", "PATH": "/usr/bin:/bin", "HOME": "/nonexistent"}
    try:
        result = subprocess.run(
            ["/usr/bin/git", "-c", f"safe.directory={path}", "-C", str(path), *args],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            env=env,
            timeout=20,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as error:
        raise EnvironmentError(f"Cannot read or stage prepared Git metadata at {path}") from error
    if result.returncode != 0:
        raise EnvironmentError(f"Cannot read or stage prepared Git metadata at {path}")
    return result.stdout


def _head(path: Path) -> str:
    try:
        revision = _git(path, "rev-parse", "HEAD").decode("ascii").strip()
    except UnicodeError as error:
        raise EnvironmentError("Non-ASCII package revision") from error
    if not (len(revision) in {40, 64} and all(c in "0123456789abcdef" for c in revision)):
        raise EnvironmentError("Package does not have an exact immutable revision")
    return revision


def _lake_origin(path: Path, locked: str) -> str | None:
    try:
        actual = _git(path, "remote", "get-url", "origin").decode("utf-8").removesuffix("\n")
    except UnicodeError as error:
        raise EnvironmentError(f"Invalid prepared origin at {path}") from error
    if actual == locked:
        return None
    # Lake compares the entire URL before checking whether the exact HEAD is
    # already present. A GitHub clone URL's optional suffix is transport spelling.
    base = actual.removesuffix(".git")
    if base == locked.removesuffix(".git") and re.fullmatch(
        r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", base
    ):
        return locked
    raise EnvironmentError(f"Prepared package origin differs from the lock: {path.name}")


def stage_lake_origin(package: PreparedPackage, path: Path) -> None:
    """Give a build the locked spelling without mutating the prepared checkout."""
    if package.lake_origin is None:
        raise EnvironmentError("No prepared origin alias was selected")
    with path.open("xb") as output:
        output.write((package.path / ".git/config").read_bytes())
    _git(
        package.path,
        "config",
        "--file",
        str(path),
        "--replace-all",
        "remote.origin.url",
        package.lake_origin,
    )


def _build_files(root: Path) -> tuple[tuple[str, int, str], ...]:
    rows: list[tuple[str, int, str]] = []
    for directory, dirnames, filenames in os.walk(root, followlinks=False):
        dirnames[:] = sorted(name for name in dirnames if not (Path(directory) / name).is_symlink())
        if len(dirnames) != len(os.listdir(directory)) - len(filenames):
            raise EnvironmentError("Linked prepared build directories are unsupported")
        for name in sorted(filenames):
            path = Path(directory) / name
            try:
                value = path.lstat()
                if not stat.S_ISREG(value.st_mode) or value.st_nlink != 1 or value.st_mode & 0o022:
                    raise EnvironmentError("Unsafe or writable prepared build artifact")
                relative = path.relative_to(root).as_posix()
                digest = hashlib.sha256()
                with path.open("rb") as stream:
                    while chunk := stream.read(4 * 1024**2):
                        digest.update(chunk)
                if path.stat().st_size != value.st_size:
                    raise EnvironmentError("Prepared build artifact changed while hashing")
                rows.append((relative, value.st_size, digest.hexdigest()))
            except OSError as error:
                raise EnvironmentError(f"Cannot hash prepared build artifact {path}") from error
    return tuple(rows)


def prepare_environment(path: Path, dependencies: tuple[Dependency, ...]) -> PreparedEnvironment:
    """Bind exact package revisions and every selected compiled artifact byte."""
    root = _protected_root(path)
    try:
        toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    except (OSError, UnicodeError) as error:
        raise EnvironmentError("Prepared environment lacks a readable toolchain pin") from error
    if toolchain != "leanprover/lean4:v4.35.0":
        raise EnvironmentError("Prepared environment is not pinned to Lean 4.35.0")
    try:
        manifest = json.loads((root / "lake-manifest.json").read_bytes())
    except (OSError, UnicodeError, ValueError) as error:
        raise EnvironmentError("Prepared environment lacks a readable Lake manifest") from error
    if type(manifest) is not dict or type(manifest.get("name")) is not str:
        raise EnvironmentError("Prepared environment manifest lacks its package name")
    root_package = manifest["name"]
    packages: list[PreparedPackage] = []
    document: list[dict[str, object]] = []
    for dependency in dependencies:
        package = (
            root
            if dependency.name == root_package
            else root / ".lake" / "packages" / dependency.name
        )
        package = _protected_root(package)
        if _head(package) != dependency.revision:
            raise EnvironmentError(f"Prepared package revision differs: {dependency.name}")
        lake_origin = _lake_origin(package, dependency.url)
        build = _protected_root(package / ".lake" / "build")
        library = _protected_root(build / "lib" / "lean")
        files = _build_files(build)
        if not any(
            name.startswith("lib/lean/") and name.endswith(".olean") for name, _, _ in files
        ):
            raise EnvironmentError(
                f"Prepared build has no compiled Lean modules: {dependency.name}"
            )
        packages.append(
            PreparedPackage(
                dependency.name, package, dependency.revision, library, files, lake_origin
            )
        )
        document.append(
            {
                "name": dependency.name,
                "url": dependency.url,
                "revision": dependency.revision,
                "build_files": [
                    {"path": name, "size": size, "sha256": digest} for name, size, digest in files
                ],
            }
        )
    # The closed ClaimPlan codec bounds control records. This inventory is
    # generated bulk data and preserves the same canonical bytes at full scale.
    encoder = json.JSONEncoder(
        sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False
    )
    digest = hashlib.sha256()
    for chunk in encoder.iterencode({"toolchain": toolchain, "packages": document}):
        digest.update(chunk.encode("utf-8"))
    digest.update(b"\n")
    identity = digest.hexdigest()
    return PreparedEnvironment(root, toolchain, tuple(packages), identity)
