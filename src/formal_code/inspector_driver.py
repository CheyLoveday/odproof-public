"""Fixed protected-inspector and upstream-baseline entry, inside the judge sandbox."""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
from pathlib import Path


def _lake_environment() -> dict[str, str]:
    env = dict(os.environ)
    if shutil.which("which") is None:
        # Lake 4.35 uses the external `which` command even for frozen exports.
        # Only this trusted judge role can write to its fresh scratch directory.
        directory = Path("/work/lake-bin")
        directory.mkdir()
        helper = directory / "which"
        with helper.open("x", encoding="ascii") as output:
            output.write(
                "#!/usr/bin/python3 -I\n"
                "import shutil, sys\n"
                "if len(sys.argv) != 2:\n"
                "    raise SystemExit(1)\n"
                "path = shutil.which(sys.argv[1])\n"
                "if path is None:\n"
                "    raise SystemExit(1)\n"
                "print(path)\n"
            )
        helper.chmod(0o500)
        env["PATH"] = str(directory) + os.pathsep + env.get("PATH", os.defpath)
    return env


def main(args: list[str]) -> int:
    if len(args) not in {1, 2} or args[0] not in {
        "inventory",
        "proof-only",
        "comparison",
        "upstream-check",
        "upstream-comparator",
    }:
        raise ValueError("Unknown protected inspector operation")
    mode = args[0]
    if mode.startswith("upstream") and len(args) != 1:
        raise ValueError("Upstream baseline takes no output selection")
    if not mode.startswith("upstream") and len(args) != 2:
        raise ValueError("Inspector requires an exact output capacity")
    if mode.startswith("upstream"):
        if mode == "upstream-check":
            argv = [
                "/opt/lean/bin/lake",
                "check",
                "--from-export",
                "/inputs/export.ndjson",
                "--paranoid",
                "--inadvisably-no-sandbox",
            ]
        else:
            argv = [
                "/opt/lean/bin/lake",
                "comparator",
                "--config",
                "/inputs/upstream.json",
                "--challenge-from-export",
                "/inputs/reference.ndjson",
                "--solution-from-export",
                "/inputs/export.ndjson",
                "--paranoid",
                "--inadvisably-no-sandbox",
            ]
        return subprocess.run(
            argv, stdin=subprocess.DEVNULL, env=_lake_environment(), check=False
        ).returncode
    try:
        capacity = int(args[1], 10)
    except ValueError as error:
        raise ValueError("Exact inspector capacity required") from error
    if not 1 <= capacity <= 1024**3:
        raise ValueError("Inspector capacity outside supported range")
    try:
        return _run_inspector(mode, capacity)
    except (OSError, subprocess.SubprocessError) as error:
        print(f"Protected inspector unavailable: {error}", file=sys.stderr)
        return 2


def _run_inspector(mode: str, capacity: int) -> int:
    env = {**os.environ, "LEAN_PATH": "/work"}
    for name in ("NameCodec", "Interfaces"):
        code = subprocess.run(
            [
                "/opt/lean/bin/lean",
                "-j1",
                "-s16384",
                "-M0",
                "--root=/trusted-lean",
                "-o",
                f"/work/{name}.olean",
                f"/trusted-lean/{name}.lean",
            ],
            stdin=subprocess.DEVNULL,
            env=env,
            check=False,
        ).returncode
        if code:
            return code if code < 0 else 2
    selected = (
        ["--inventory-only", "/inputs/export.ndjson"]
        if mode == "inventory"
        else ["--proof-only", "/inputs/export.ndjson", "/inputs/audit.json"]
        if mode == "proof-only"
        else ["/inputs/reference.ndjson", "/inputs/export.ndjson", "/inputs/compare.json"]
    )
    with Path("/work/inspect.json").open("xb") as output:
        code = subprocess.run(
            [
                "/opt/lean/bin/lean",
                "--root=/inputs",
                "--run",
                "/inputs/Inspect.lean",
                *selected,
                "--max-output-bytes",
                str(capacity),
            ],
            stdin=subprocess.DEVNULL,
            stdout=output,
            env=env,
            check=False,
        ).returncode
    # The pinned Lean main reserves 3 for an explicit audit/comparison rejection.
    # A compiler or invocation failure may return 1 without running that main.
    if code == 3:
        return 1
    return code if code <= 0 else 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
