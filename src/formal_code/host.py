"""Read-only host diagnostics shared by local, VM and hosted Linux operators.

Nothing here provisions a host, starts a process, imports a provider SDK, reads
candidate source or grants native qualification. Present interfaces are weaker
than demonstrated namespace, resource and cleanup behavior.
"""

from __future__ import annotations

import os
import platform
import sys
from pathlib import Path

from formal_code.native import Allocation, NativeError, delegated_root, inspect_delegated_root
from formal_code.verify import _TOOL_NAMES


def inspect_host(allocation: Allocation, *, cgroup_root: Path | None = None) -> dict[str, object]:
    """Observe installation/delegation requirements without changing the host."""
    if type(allocation) is not Allocation:
        raise NativeError("An explicit native allocation is required")
    checks: list[dict[str, str]] = []

    def add(name: str, status: str, detail: str, action: str = "") -> None:
        checks.append({"name": name, "status": status, "detail": detail, "action": action})

    linux = sys.platform == "linux"
    machine = platform.machine()
    add(
        "linux",
        "OBSERVED" if linux else "MISSING",
        sys.platform,
        "" if linux else "Run the native verifier on local Linux, a Linux VM or a Modal VM.",
    )
    python_supported = sys.version_info[:2] == (3, 12)
    add(
        "python",
        "OBSERVED" if python_supported else "MISSING",
        ".".join(str(n) for n in sys.version_info[:3]),
        "" if python_supported else "Install odProof in its own Python 3.12 environment.",
    )
    root: Path | None = None
    if linux:
        architecture_supported = machine.lower() in {"x86_64", "amd64"}
        add(
            "architecture",
            "OBSERVED" if architecture_supported else "MISSING",
            machine,
            "" if architecture_supported else "The current pinned native tool profile is x86_64.",
        )
        tools = [Path("/opt/lean/bin") / name for name in _TOOL_NAMES]
        tools.extend((Path("/usr/bin/bwrap"), Path("/usr/bin/python3")))
        for tool in tools:
            try:
                available = tool.is_file() and os.access(tool, os.X_OK)
                detail = str(tool)
            except OSError as error:
                available = False
                detail = f"{tool}: {error}"
            add(
                "tool:" + tool.name,
                "OBSERVED" if available else "MISSING",
                detail,
                "" if available else "Install the pinned trusted tool at this native-profile path.",
            )
        namespaces = ("user", "mnt", "pid", "net", "ipc", "uts", "cgroup")
        for name in namespaces:
            interface = Path("/proc/self/ns") / name
            try:
                present = interface.exists()
                detail = str(interface)
            except OSError as error:
                present = False
                detail = f"{interface}: {error}"
            add(
                "namespace:" + name,
                "OBSERVED" if present else "MISSING",
                detail,
                "Creation/permissions remain untested; kernel and host security policy must allow them.",
            )
        try:
            root = delegated_root(cgroup_root)
            inspect_delegated_root(root, allocation)
            add("delegated_cgroup", "OBSERVED", str(root))
        except (NativeError, OSError) as error:
            add(
                "delegated_cgroup",
                "MISSING",
                str(error),
                "Prepare an owned cgroup-v2 parent with cpu/memory/pids enabled and a reserved "
                "supervisor leaf; use --cgroup-root for an independently prepared equivalent.",
            )
    else:
        add("linux_interfaces", "NOT_TESTED", "Linux tools, namespaces and cgroups were not read.")
    missing = any(row["status"] == "MISSING" for row in checks)
    return {
        "operation": "doctor",
        "status": "NEEDS_SETUP" if missing else "PREREQUISITES_OBSERVED",
        "exit_code": 3 if missing else 0,
        "scope": "READ_ONLY_INSTALLATION_AND_DELEGATION",
        "machine": machine,
        "cgroup_root": str(root) if root is not None else None,
        "supervisor_reserve_bytes": allocation.supervisor_reserve_bytes,
        "checks": checks,
        "native_qualification": "NOT_ESTABLISHED",
        "tool_versions_and_identities": "NOT_CHECKED",
        "remaining_live_checks": [
            "namespace creation, protected mounts, network and supervisor isolation",
            "resource enforcement and sticky exhaustion events",
            "orphan reaping and whole-cgroup cleanup",
            "the complete selected verification, comparison and Claim Closure acceptance",
        ],
        "setup_guide": "docs/EXECUTION_OPTIONS.md",
    }
