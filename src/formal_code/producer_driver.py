"""Trusted producer entry: compiled candidate files are read-only data inputs.

Only run inside its own native sandbox after the build cgroup has been reaped.
No build process, candidate instructions, extension interpreter or plugin is run
in this role. The protected judge never sees candidate compiled artifacts.
"""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path


def main() -> int:
    config = json.loads(Path("/inputs/project-config.json").read_bytes())
    packages = config["environment_packages"]
    if type(packages) is not list or not all(type(name) is str for name in packages):
        raise ValueError("Frozen package inventory required")
    # Compile trusted imports using only the trusted toolchain. Candidate
    # search paths are added only for the subsequent data-only import.
    env = {**os.environ, "LEAN_PATH": "/work"}
    lean = ["/opt/lean/bin/lean", "-j1", "-s16384", "-M0", "--root=/trusted-lean"]
    code = subprocess.run(
        [*lean, "-o", "/work/Interfaces.olean", "/trusted-lean/Interfaces.lean"],
        stdin=subprocess.DEVNULL,
        env=env,
        check=False,
    ).returncode
    if code:
        return code
    # Inventory's trusted main appends the data search paths only after its
    # own imports have loaded. Candidate paths cannot shadow helper imports.
    with Path("/work/export.ndjson").open("xb") as output:
        # Export traverses deep proof terms. Its larger thread stack remains
        # inside the export stage's cgroup memory budget.
        return subprocess.run(
            [
                "/opt/lean/bin/lean",
                "-j1",
                "-s131072",
                "-M0",
                "--root=/trusted-lean",
                "--run",
                "/trusted-lean/Inventory.lean",
            ],
            stdin=subprocess.DEVNULL,
            stdout=output,
            env=env,
            check=False,
        ).returncode


if __name__ == "__main__":
    raise SystemExit(main())
