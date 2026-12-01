"""Trusted build/inventory/export steps, invoked only inside a native sandbox."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path
from typing import BinaryIO, cast


def _config() -> dict[str, object]:
    value = json.loads(Path("/inputs/project-config.json").read_bytes())
    if type(value) is not dict:
        raise ValueError("Project configuration must be an object")
    return value


def _run(argv: list[str], *, env: dict[str, str], stdout: BinaryIO | None = None) -> int:
    return subprocess.run(
        argv,
        stdin=subprocess.DEVNULL,
        stdout=stdout,
        env=env,
        check=False,
    ).returncode


def main(args: list[str]) -> int:
    if len(args) != 1 or args[0] not in {"candidate", "reference"}:
        raise ValueError("One isolated build role is required")
    role = args[0]
    config = _config()
    root = "/inputs/proofs/" + role
    modules_value = config["root_modules"]
    if (
        type(modules_value) is not list
        or not modules_value
        or not all(type(n) is str for n in modules_value)
    ):
        raise ValueError("Selected root modules must be a nonempty string list")
    modules = cast(list[str], modules_value)
    # Only the independently staged packages admitted by the request are visible.
    packages_value = config.get("environment_packages", [])
    if type(packages_value) is not list or not all(type(n) is str for n in packages_value):
        raise ValueError("Frozen package names must be strings")
    packages = cast(list[str], packages_value)
    command = [
        "/opt/lean/bin/lake",
        "--offline",
        "--no-cache",
        "--fail-fast",
        "-d",
        root,
        "--file=" + root + "/lakefile.toml",
    ]
    env = dict(os.environ)
    code = _run([*command, "build", *("+" + n + ":olean" for n in modules)], env=env)
    if code:
        return code
    env["LEAN_PATH"] = ":".join(
        [
            "/work/build/lib/lean",
            *(f"{root}/.lake/packages/{name}/.lake/build/lib/lean" for name in packages),
        ]
    )
    aggregate = "_FormalCodeProjectRoot"
    code = _run(
        [
            "/opt/lean/bin/lean",
            "-j1",
            "-s16384",
            "-M0",
            "--root=" + root,
            "-o",
            "/work/build/lib/lean/" + aggregate + ".olean",
            root + "/" + aggregate + ".lean",
        ],
        env=env,
    )
    if code:
        return code
    # Candidate code is stopped and its whole cgroup retired before a separate
    # trusted producer reads these compiled artifacts through read-only mounts.
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
