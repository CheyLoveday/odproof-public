"""Fixed checker command contracts; six exits alone are not verification.

The commands and Nanoda settings are adapted from formal-code's pinned main
revision. Strict all-exported-axiom auditing is separately required: Nanoda's
selected configuration deliberately does not reject unpermitted axioms itself.
This module never starts a process or reads candidate data.
"""

import hashlib
import json
import os
import re
import stat
from dataclasses import dataclass
from pathlib import Path

CHECKERS = (
    "leanchecker",
    "leanchecker-paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "con-ron",
)


class CheckerError(ValueError):
    """A requested checker is not one of the fixed supported tools."""


NANODA_BINARY_NAME = "selected-nanoda"
NANODA_SANDBOX_PATH = f"/inputs/{NANODA_BINARY_NAME}"
_NANODA_BINARY_BYTES = 32 * 1024**2


@dataclass(frozen=True, slots=True)
class NanodaBinary:
    """Operator-selected trusted Linux checker, independent of candidate input."""

    path: Path
    sha256: str

    def __post_init__(self) -> None:
        if not isinstance(self.path, Path) or (
            type(self.sha256) is not str or re.fullmatch(r"[0-9a-f]{64}", self.sha256) is None
        ):
            raise CheckerError("Select a trusted Nanoda binary as PATH@SHA256")

    @classmethod
    def parse(cls, value: str) -> "NanodaBinary":
        path, _, digest = value.rpartition("@")
        if not path:
            raise CheckerError("Select a trusted Nanoda binary as PATH@SHA256")
        return cls(Path(path), digest)

    def read(self) -> bytes:
        """Freeze one regular file and verify the exact bytes before staging it."""
        try:
            fd = os.open(self.path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
            with os.fdopen(fd, "rb") as stream:
                info = os.fstat(stream.fileno())
                if not stat.S_ISREG(info.st_mode) or not 0 < info.st_size <= _NANODA_BINARY_BYTES:
                    raise CheckerError("Selected Nanoda must be a regular file up to 32 MiB")
                raw = stream.read(_NANODA_BINARY_BYTES + 1)
        except OSError as error:
            raise CheckerError("Cannot read the selected Nanoda binary") from error
        if len(raw) != info.st_size or hashlib.sha256(raw).hexdigest() != self.sha256:
            raise CheckerError("Selected Nanoda binary differs from its pinned SHA-256")
        if (
            len(raw) < 64
            or raw[:7] != b"\x7fELF\x02\x01\x01"
            or int.from_bytes(raw[16:18], "little") not in (2, 3)
            or raw[18:20] != b"\x3e\x00"
        ):
            raise CheckerError("Selected Nanoda binary must be a Linux x86-64 ELF executable")
        return raw


def checker_argv(
    name: object, *, selected_nanoda: bool = False, lean_diagnostics: bool = False
) -> tuple[str, ...]:
    """Return the exact pinned command for a trusted runner's protected mounts."""
    if type(name) is not str or name not in CHECKERS:
        raise CheckerError("Unknown checker")
    export = "/inputs/export.ndjson"
    if name in ("leanchecker", "leanchecker-paranoid"):
        verbosity = () if lean_diagnostics else ("--silent",)
        return ("/opt/lean/bin/" + name, *verbosity, "--from-export", export)
    if name == "lean4lean":
        return ("/opt/lean/bin/lean4lean", "--import", export)
    if name == "nanoda":
        binary = NANODA_SANDBOX_PATH if selected_nanoda else "/opt/lean/bin/nanoda_bin"
        return (binary, "/inputs/nanoda.json")
    return ("/opt/lean/bin/" + name, export)


def nanoda_config() -> bytes:
    """Return the fixed canonical config; this is not a strict axiom audit."""
    config = {
        "export_file_path": "/inputs/export.ndjson",
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "use_stdin": False,
        "unpermitted_axiom_hard_error": False,
        "num_threads": 4,
        "nat_extension": True,
        "string_extension": True,
    }
    return (json.dumps(config, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")


def all_six_succeeded(rows: object) -> bool:
    """Require distinct complete typed-zero outcomes, without asserting verification."""
    if type(rows) is not tuple or len(rows) != len(CHECKERS):
        return False
    names: set[str] = set()
    for row in rows:
        if type(row) is not tuple or len(row) != 3:
            return False
        name, code, complete = row
        if (
            type(name) is not str
            or name not in CHECKERS
            or name in names
            or type(code) is not int
            or code != 0
            or complete is not True
        ):
            return False
        names.add(name)
    return names == set(CHECKERS)
