"""Non-executing selection of a deliberately narrow Lake TOML subset.

Package metadata and default targets are preserved in the exact Lake TOML.
A library accepts name, srcDir and roots, including namespaces with no root
file. Custom globs, local options, executable targets, plugins and hooks are
rejected. Git and scoped registry dependencies need a Lake JSON manifest with
exact Git revisions, including transitive packages.
Only the selected Lean 4.35.0 toolchain is accepted. No source is executed,
compiled, downloaded or trusted here; later snapshot and isolation remain required.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import stat
import tomllib
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath
from typing import Literal, cast

_OPEN_DIR_FD_SUPPORTED = os.open in os.supports_dir_fd
_STAT_DIR_FD_SUPPORTED = os.stat in os.supports_dir_fd
_STAT_NOFOLLOW_SUPPORTED = os.stat in os.supports_follow_symlinks


class UnsupportedConfiguration(ValueError):
    """The selected input is invalid or outside the explicitly supported subset."""


@dataclass(frozen=True, slots=True)
class LeanOption:
    name: str
    kind: Literal["bool", "int", "str"]
    value: bool | int | str


@dataclass(frozen=True, slots=True)
class Library:
    name: str
    source_dir: str
    roots: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class Dependency:
    name: str
    url: str
    revision: str
    input_revision: str | None
    inherited: bool
    scope: str = ""
    config_file: str = "lakefile"


@dataclass(frozen=True, slots=True)
class ProjectConfiguration:
    name: str
    toolchain: str
    libraries: tuple[Library, ...]
    options: tuple[LeanOption, ...]
    dependencies: tuple[Dependency, ...]
    # Exact selected metadata bytes allow the later snapshot to bind its inputs.
    lakefile: bytes
    toolchain_file: bytes
    manifest: bytes | None
    # Local discovery observation used only when creating the bound source archive.
    namespace_only_roots: tuple[str, ...] = field(default=(), compare=False, repr=False)

    @property
    def metadata_sha256(self) -> tuple[tuple[str, str], ...]:
        values = [("lakefile.toml", self.lakefile), ("lean-toolchain", self.toolchain_file)]
        if self.manifest is not None:
            values.append(("lake-manifest.json", self.manifest))
        return tuple((name, hashlib.sha256(raw).hexdigest()) for name, raw in values)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise UnsupportedConfiguration(message)


def _closed(value: object, allowed: set[str], label: str) -> dict[str, object]:
    _require(type(value) is dict, f"{label} must be a table")
    table = cast(dict[str, object], value)
    extra = set(table) - allowed
    _require(not extra, f"{label} contains unsupported keys: {', '.join(sorted(extra))}")
    return table


def _read(root: Path, name: str) -> bytes:
    """Read one metadata file using opened identities and no-follow controls.

    This is a local metadata read, not the later snapshot's cross-file binding.
    Missing OS controls are a closed failure, never a weaker fallback.
    """
    _require(
        all(hasattr(os, flag) for flag in ("O_DIRECTORY", "O_NOFOLLOW", "O_NONBLOCK"))
        and _OPEN_DIR_FD_SUPPORTED
        and _STAT_DIR_FD_SUPPORTED
        and _STAT_NOFOLLOW_SUPPORTED,
        "Required safe file-opening controls unavailable",
    )
    root_fd = None
    file_fd = None
    try:
        root_fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_NONBLOCK)
        root_identity = os.fstat(root_fd)
        file_fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=root_fd)
        before = os.fstat(file_fd)
        _require(
            stat.S_ISREG(before.st_mode) and before.st_nlink == 1,
            f"Unsafe metadata file: {name}",
        )
        chunks = []
        remaining = before.st_size
        while remaining:
            chunk = os.read(file_fd, min(remaining, 1024 * 1024))
            if not chunk:
                break
            chunks.append(chunk)
            remaining -= len(chunk)
        data = b"".join(chunks)

        def identity(value: os.stat_result) -> tuple[int, ...]:
            return (
                value.st_dev,
                value.st_ino,
                value.st_mode,
                value.st_nlink,
                value.st_size,
                value.st_mtime_ns,
                value.st_ctime_ns,
            )

        after = os.fstat(file_fd)
        current = os.stat(name, dir_fd=root_fd, follow_symlinks=False)
        root_now = os.stat(root, follow_symlinks=False)
        _require(
            len(data) == before.st_size
            and identity(before) == identity(after) == identity(current)
            and stat.S_ISDIR(root_now.st_mode)
            and (root_identity.st_dev, root_identity.st_ino) == (root_now.st_dev, root_now.st_ino),
            f"Metadata changed while reading: {name}",
        )
        return data
    except FileNotFoundError as error:
        raise UnsupportedConfiguration(f"Missing required {name}") from error
    except OSError as error:
        raise UnsupportedConfiguration(f"Cannot read {name}") from error
    finally:
        if file_fd is not None:
            os.close(file_fd)
        if root_fd is not None:
            os.close(root_fd)


def _name(value: object, label: str) -> str:
    _require(type(value) is str and bool(value), f"{label} must be a nonempty string")
    assert isinstance(value, str)
    _require(all(part.isidentifier() for part in value.split(".")), f"Invalid {label}: {value}")
    return value


def _directory(value: object, label: str, *, allow_lake: bool = False) -> str:
    _require(type(value) is str and bool(value), f"{label} must be a path string")
    assert isinstance(value, str)
    _require("\\" not in value and "\x00" not in value, f"Unsafe {label}")
    path = PurePosixPath(value)
    _require(not path.is_absolute() and ".." not in path.parts, f"Unsafe {label}")
    _require(
        not any(p == ".git" or (p == ".lake" and not allow_lake) for p in path.parts),
        f"Unsafe {label}",
    )
    return path.as_posix()


def _namespace_only_root(root: Path, directory: str, module: str) -> str | None:
    path = root / directory / Path(*module.split("."))
    relative = path.relative_to(root)
    for i in range(1, len(relative.parts) + 1):
        _require(
            not (root / Path(*relative.parts[:i])).is_symlink(),
            "Linked source paths are unsupported",
        )
    file = path.with_suffix(".lean")
    _require(not file.is_symlink(), "Linked source paths are unsupported")
    if file.is_file():
        return None
    _require(path.is_dir(), f"No source file or namespace for declared root {module}")
    return relative.with_suffix(".lean").as_posix()


def _scope(value: object) -> str:
    _require(
        type(value) is str
        and (not value or re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9-]*", value) is not None),
        "Unsupported scope in Lake dependency",
    )
    return cast(str, value)


def _options(value: object) -> tuple[LeanOption, ...]:
    result: dict[str, LeanOption] = {}

    def add(name: object, item: object) -> None:
        full = _name(name, "Lean option name")
        _require(full not in result, f"Duplicate Lean option: {full}")
        kinds = {bool: "bool", int: "int", str: "str"}
        _require(type(item) in kinds, f"Unsupported Lean option value: {full}")
        _require(type(item) is not int or item >= 0, f"Negative Lean option value: {full}")
        # The separate kind preserves the distinction between False and 0.
        result[full] = LeanOption(full, kinds[type(item)], item)  # type: ignore[arg-type]

    def visit(table: dict[str, object], prefix: str = "") -> None:
        for key, item in table.items():
            _require(
                type(key) is str and key.isidentifier(),
                "Unsupported Lean option table component",
            )
            name = f"{prefix}.{key}" if prefix else key
            if type(item) is dict:
                _require(bool(item), f"Empty Lean option table: {name}")
                visit(item, name)
            else:
                add(name, item)

    if type(value) is dict:
        visit(value)
    elif type(value) is list:
        for row in value:
            table = _closed(row, {"name", "value"}, "Lean option")
            _require(set(table) == {"name", "value"}, "Lean option needs name and value")
            add(table["name"], table["value"])
    else:
        raise UnsupportedConfiguration("leanOptions must be a table or name/value array")
    return tuple(result[name] for name in sorted(result))


def _json_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    value: dict[str, object] = {}
    for key, item in pairs:
        # JSON permits escaped lone surrogates; they are not Unicode scalars
        # and cannot represent a stable selected path, URL, name, or revision.
        key.encode("utf-8", "strict")
        if type(item) is str:
            item.encode("utf-8", "strict")
        _require(key not in value, f"Duplicate manifest key: {key}")
        value[key] = item
    return value


def _pins(
    raw: bytes, requires: list[dict[str, object]], package_name: str
) -> tuple[Dependency, ...]:
    try:
        document = json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=_json_pairs,
            parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)),
        )
    except RecursionError as error:
        raise UnsupportedConfiguration("Lake dependency manifest nesting is unsupported") from error
    except UnicodeError as error:
        raise UnsupportedConfiguration("Invalid Unicode in Lake dependency manifest") from error
    except ValueError as error:
        raise UnsupportedConfiguration("Invalid Lake dependency manifest") from error
    manifest = _closed(
        document,
        {"version", "packagesDir", "packages", "name", "lakeDir", "fixedToolchain"},
        "Lake manifest",
    )
    _require(
        type(manifest.get("version")) is str
        and manifest.get("version") in {"1.1.0", "1.2.0", "1.3.0"},
        "Unsupported Lake manifest version",
    )
    _require(manifest.get("name") == package_name, "Lake manifest package name differs")
    for key, default in (("packagesDir", ".lake/packages"), ("lakeDir", ".lake")):
        if key in manifest:
            _require(
                _directory(manifest[key], f"manifest {key}", allow_lake=True) == default,
                f"Unsupported manifest {key} layout",
            )
    if "fixedToolchain" in manifest:
        _require(type(manifest["fixedToolchain"]) is bool, "Invalid manifest fixedToolchain")
    packages = manifest.get("packages")
    _require(type(packages) is list, "Lake manifest packages must be a list")
    seen: dict[str, Dependency] = {}
    allowed = {
        "name",
        "type",
        "url",
        "rev",
        "inputRev",
        "inherited",
        "scope",
        "subDir",
        "configFile",
        "manifestFile",
    }
    for item in cast(list[object], packages):
        row = _closed(item, allowed, "manifest package")
        name = _name(row.get("name"), "dependency name")
        _require(name not in seen, f"Duplicate dependency: {name}")
        _require(row.get("type") == "git", f"Only Git dependency pins are supported: {name}")
        url, rev, selected = row.get("url"), row.get("rev"), row.get("inputRev")
        inherited = row.get("inherited")
        _require(type(url) is str and bool(url), f"Missing Git URL: {name}")
        _require(
            type(rev) is str and re.fullmatch(r"(?:[0-9a-f]{40}|[0-9a-f]{64})", rev) is not None,
            f"Dependency lacks an exact Git revision: {name}",
        )
        _require(
            selected is None or type(selected) is str, f"Invalid dependency input revision: {name}"
        )
        _require(type(inherited) is bool, f"Invalid dependency inheritance: {name}")
        _require(row.get("subDir") is None, f"Dependency subdirectories are unsupported: {name}")
        scope = _scope(row.get("scope", ""))
        config_file = row.get("configFile", "lakefile")
        _require(
            type(config_file) is str
            and config_file in {"lakefile", "lakefile.toml", "lakefile.lean"},
            f"Unsupported configFile: {name}",
        )
        _require(
            row.get("manifestFile", "lake-manifest.json") == "lake-manifest.json",
            f"Unsupported manifestFile: {name}",
        )
        seen[name] = Dependency(
            name,
            cast(str, url),
            cast(str, rev),
            cast(str | None, selected),
            cast(bool, inherited),
            scope,
            cast(str, config_file),
        )
    for require in requires:
        name = _name(require.get("name"), "dependency name")
        url, rev = require.get("git"), require.get("rev")
        scope = _scope(require.get("scope", ""))
        _require(
            (scope != "" and "git" not in require) or (type(url) is str and bool(url)),
            f"Git URL or registry scope required for dependency {name}",
        )
        _require(
            rev is None or (type(rev) is str and bool(rev)), f"Invalid selected revision: {name}"
        )
        _require(name in seen, f"Manifest omits dependency: {name}")
        pin = seen[name]
        _require(
            (url is None or pin.url == url)
            and pin.scope == scope
            and pin.input_revision == rev
            and not pin.inherited,
            f"Manifest disagrees with declared dependency: {name}",
        )
    _require(
        len({row.get("name") for row in requires}) == len(requires), "Duplicate declared dependency"
    )
    _require(
        all(
            pin.inherited or name in {r.get("name") for r in requires} for name, pin in seen.items()
        ),
        "Manifest contains undeclared direct dependency",
    )
    _require(
        bool(requires) or not seen, "Manifest contains dependencies with no direct requirements"
    )
    return tuple(seen[name] for name in sorted(seen))


def _parse_metadata_fields(
    raw: bytes, toolchain_raw: bytes
) -> tuple[str, str, tuple[Library, ...], tuple[LeanOption, ...], list[dict[str, object]]]:
    """Parse supported metadata once, without reading project paths or executing code."""
    try:
        parsed = tomllib.loads(raw.decode("utf-8"))
    except (UnicodeError, tomllib.TOMLDecodeError) as error:
        raise UnsupportedConfiguration("Invalid UTF-8 Lake TOML configuration") from error
    table = _closed(
        parsed,
        {
            "name",
            "srcDir",
            "leanOptions",
            "lean_lib",
            "require",
            "version",
            "keywords",
            "defaultTargets",
            "requiresModuleSystem",
        },
        "Lake package",
    )
    name = _name(table.get("name"), "package name")
    if "version" in table:
        version = table["version"]
        _require(
            type(version) is str
            and re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.-]+)?", version) is not None,
            "Unsupported Lake package version",
        )
    keywords = table.get("keywords", [])
    _require(
        type(keywords) is list and all(type(item) is str for item in keywords),
        "Lake package keywords must be strings",
    )
    defaults = table.get("defaultTargets", [])
    _require(type(defaults) is list, "defaultTargets must be a list of names")
    for default in cast(list[object], defaults):
        _name(default, "default target")
    _require(
        type(table.get("requiresModuleSystem", False)) is bool,
        "requiresModuleSystem must be a Boolean",
    )
    source_dir = _directory(table.get("srcDir", "."), "package srcDir")
    try:
        toolchain = toolchain_raw.decode("utf-8").strip()
    except UnicodeError as error:
        raise UnsupportedConfiguration("Invalid UTF-8 lean-toolchain") from error
    _require(
        toolchain == "leanprover/lean4:v4.35.0",
        "Unsupported or unpinned Lean toolchain",
    )
    rows = table.get("lean_lib")
    _require(type(rows) is list and bool(rows), "At least one Lean library is required")
    libraries: list[Library] = []
    for row in cast(list[object], rows):
        library = _closed(row, {"name", "srcDir", "roots"}, "Lean library")
        lib_name = _name(library.get("name"), "library name")
        subdir = _directory(library.get("srcDir", "."), "library srcDir")
        directory = (PurePosixPath(source_dir) / subdir).as_posix()
        roots = library.get("roots", [lib_name])
        _require(type(roots) is list and bool(roots), f"Library roots required: {lib_name}")
        module_roots = tuple(_name(item, "library root") for item in cast(list[object], roots))
        _require(len(set(module_roots)) == len(module_roots), f"Duplicate roots: {lib_name}")
        _require(
            not any(
                new == old or new.startswith(old + ".") or old.startswith(new + ".")
                for new in module_roots
                for prior in libraries
                for old in prior.roots
            ),
            f"Overlapping library roots are unsupported: {lib_name}",
        )
        libraries.append(Library(lib_name, directory, module_roots))
    _require(len({lib.name for lib in libraries}) == len(libraries), "Duplicate library name")
    requires_raw = table.get("require", [])
    _require(type(requires_raw) is list, "require must be an array of tables")
    requires = [
        _closed(row, {"name", "git", "rev", "scope"}, "dependency")
        for row in cast(list[object], requires_raw)
    ]
    return name, toolchain, tuple(libraries), _options(table.get("leanOptions", {})), requires


def _metadata_fields(
    raw: bytes, toolchain_raw: bytes
) -> tuple[str, str, tuple[Library, ...], tuple[LeanOption, ...], list[dict[str, object]]]:
    try:
        return _parse_metadata_fields(raw, toolchain_raw)
    except RecursionError as error:
        raise UnsupportedConfiguration("Lake TOML nesting is unsupported") from error


def _dependencies(
    manifest: bytes | None, requires: list[dict[str, object]], name: str
) -> tuple[Dependency, ...]:
    if manifest is None:
        _require(not requires, "Missing required lake-manifest.json")
        return ()
    return _pins(manifest, requires, name)


def _same_projection(actual: object, expected: object) -> bool:
    """Compare the small typed metadata projection without Python bool/int coercion."""
    if type(actual) is not type(expected):
        return False
    if type(expected) is tuple:
        actual_tuple = cast(tuple[object, ...], actual)
        expected_tuple = cast(tuple[object, ...], expected)
        return len(actual_tuple) == len(expected_tuple) and all(
            _same_projection(left, right)
            for left, right in zip(actual_tuple, expected_tuple, strict=True)
        )
    if type(expected) is Library:
        library = cast(Library, actual)
        return _same_projection(
            (library.name, library.source_dir, library.roots),
            (expected.name, expected.source_dir, expected.roots),
        )
    if type(expected) is LeanOption:
        option = cast(LeanOption, actual)
        return _same_projection(
            (option.name, option.kind, option.value),
            (expected.name, expected.kind, expected.value),
        )
    if type(expected) is Dependency:
        dependency = cast(Dependency, actual)
        return _same_projection(
            (
                dependency.name,
                dependency.url,
                dependency.revision,
                dependency.input_revision,
                dependency.inherited,
                dependency.scope,
                dependency.config_file,
            ),
            (
                expected.name,
                expected.url,
                expected.revision,
                expected.input_revision,
                expected.inherited,
                expected.scope,
                expected.config_file,
            ),
        )
    if type(expected) in (str, int, bool, type(None)):
        return bool(actual == expected)
    return False


def validate_configuration(configuration: object) -> None:
    """Reject projections not exactly derived from the bound metadata bytes.

    This validates the metadata projection only. Source-file existence and
    snapshot membership are checked separately by their respective callers.
    """
    _require(type(configuration) is ProjectConfiguration, "Project configuration required")
    selected = cast(ProjectConfiguration, configuration)
    _require(
        type(selected.lakefile) is bytes
        and type(selected.toolchain_file) is bytes
        and (selected.manifest is None or type(selected.manifest) is bytes),
        "Configuration metadata must be exact bytes",
    )
    name, toolchain, libraries, options, requires = _metadata_fields(
        selected.lakefile, selected.toolchain_file
    )
    dependencies = _dependencies(selected.manifest, requires, name)
    actual = (
        selected.name,
        selected.toolchain,
        selected.libraries,
        selected.options,
        selected.dependencies,
    )
    expected = (name, toolchain, libraries, options, dependencies)
    _require(
        _same_projection(actual, expected), "Configuration projection differs from bound metadata"
    )


def discover(project: Path) -> ProjectConfiguration:
    """Read one explicitly selected project without loading any candidate code."""
    root = Path(project).absolute()
    _require(root.is_dir() and not root.is_symlink(), "Project directory unavailable or linked")
    _require(
        not (root / "lakefile.lean").exists() and not (root / "lakefile.lean").is_symlink(),
        "Executable lakefile.lean is unsupported",
    )
    raw = _read(root, "lakefile.toml")
    toolchain_raw = _read(root, "lean-toolchain")
    name, toolchain, libraries, options, requires = _metadata_fields(raw, toolchain_raw)
    namespace_only_roots = tuple(
        path
        for library in libraries
        for module in library.roots
        if (path := _namespace_only_root(root, library.source_dir, module)) is not None
    )
    manifest_path = root / "lake-manifest.json"
    manifest = (
        _read(root, "lake-manifest.json")
        if requires or manifest_path.exists() or manifest_path.is_symlink()
        else None
    )
    pins = _dependencies(manifest, requires, name)
    return ProjectConfiguration(
        name,
        toolchain,
        libraries,
        options,
        pins,
        raw,
        toolchain_raw,
        manifest,
        namespace_only_roots,
    )
