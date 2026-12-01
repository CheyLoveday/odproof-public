"""Read-only sizing from a frozen selection and optional progress observations."""

from __future__ import annotations

import json
import re
from decimal import Decimal, InvalidOperation
from pathlib import Path, PurePosixPath
from typing import Any

from formal_code.evidence import _pairs, _reject_constant
from formal_code.verify import RequestError


def read_object(path: Path, *, exact_decimals: bool = False) -> dict[str, Any]:
    try:
        with path.open("rb") as stream:
            raw = stream.read(64 * 1024 + 1)
        if len(raw) > 64 * 1024:
            raise ValueError("configuration exceeds 64 KiB")
        value = json.loads(
            raw,
            object_pairs_hook=_pairs,
            parse_constant=_reject_constant,
            parse_float=Decimal if exact_decimals else None,
        )
        if type(value) is not dict:
            raise ValueError("expected a JSON object")
        return value
    except (OSError, ValueError, InvalidOperation) as error:
        raise RequestError(f"Cannot read {path}: {error}") from error


def focused_selection(path: Path) -> list[dict[str, Any]]:
    manifest = read_object(path)
    if set(manifest) != {"checks"}:
        raise RequestError("Focused selection requires a checks list")
    return focused_order(manifest.get("checks"))


def focused_order(checks: object) -> list[dict[str, Any]]:
    if type(checks) is not list or not checks:
        raise RequestError("Focused selection requires a nonempty checks list")
    ids: set[str] = set()
    for row in checks:
        if type(row) is not dict:
            raise RequestError("A focused check must be an object")
        identity = row.get("id")
        required = row.get("requires")
        if (
            type(identity) is not str
            or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]{0,119}", identity)
            or identity in ids
            or type(required) is not list
            or any(type(item) is not str for item in required)
            or len(set(required)) != len(required)
        ):
            raise RequestError("Invalid or duplicate focused check ID or prerequisite")
        ids.add(identity)
        if set(row) == {"id", "requires", "module"}:
            module = row["module"]
            if type(module) is not str or any(
                not part.isidentifier() for part in module.split(".")
            ):
                raise RequestError(f"Invalid module target for {identity}")
            continue
        fields = {"id", "requires", "scratch", "sha256", "axioms"}
        if not fields <= row.keys() or row.keys() - fields - {"type_witnesses"}:
            raise RequestError(f"Select a module or a bound scratch check for {identity}")
        scratch = row["scratch"]
        digest = row["sha256"]
        roots = row["axioms"]
        if type(scratch) is not str or "\x00" in scratch or "\\" in scratch:
            raise RequestError(f"Invalid scratch path for {identity}")
        relative = PurePosixPath(scratch)
        if (
            relative.is_absolute()
            or ".." in relative.parts
            or relative.as_posix() != scratch
            or relative.suffix != ".lean"
            or type(digest) is not str
            or not re.fullmatch(r"[0-9a-f]{64}", digest)
            or type(roots) is not dict
            or not roots
            or any(
                not root
                or any(not part.isidentifier() for part in root.split("."))
                or type(axioms) is not list
                or any(
                    type(name) is not str
                    or any(not part.isidentifier() for part in name.split("."))
                    for name in axioms
                )
                or len(set(axioms)) != len(axioms)
                for root, axioms in roots.items()
            )
        ):
            raise RequestError(
                f"Invalid scratch path, source hash or axiom selection for {identity}"
            )
        if "type_witnesses" in row:
            witnesses = row["type_witnesses"]
            if (
                type(witnesses) is not dict
                or witnesses.keys() != roots.keys()
                or any(
                    type(name) is not str
                    or name == root
                    or any(not part.isidentifier() for part in name.split("."))
                    for root, name in witnesses.items()
                )
            ):
                raise RequestError(
                    f"Select one independently named statement witness per queried root for {identity}"
                )
    missing = {item for row in checks for item in row["requires"]} - ids
    if missing:
        raise RequestError("Unknown focused prerequisites: " + ", ".join(sorted(missing)))
    pending = list(checks)
    order = []
    succeeded: set[str] = set()
    while pending:
        selected = next((row for row in pending if succeeded.issuperset(row["requires"])), None)
        if selected is None:
            raise RequestError("Focused check prerequisites contain a cycle")
        pending.remove(selected)
        order.append(selected)
        succeeded.add(selected["id"])
    return order


def observations(path: Path) -> dict[str, Any]:
    """Summarize one saved progress stream without using it as run evidence."""
    run_id = None
    selection = None
    stages: dict[str, int] = {}
    retained = None
    vm_elapsed = None
    try:
        with path.open("rb") as stream:
            while raw := stream.readline(64 * 1024 + 1):
                if len(raw) > 64 * 1024:
                    raise ValueError("oversized progress event")
                if not raw.lstrip().startswith(b"{"):
                    continue
                try:
                    event = json.loads(raw)
                except ValueError:
                    if not raw.endswith(b"\n"):
                        break  # The observer may have stopped during its last write.
                    raise
                if type(event) is not dict or event.get("kind") != "NATIVE_PROGRESS_V1":
                    continue
                identity = event.get("run_id")
                if type(identity) is not str or (run_id is not None and run_id != identity):
                    raise ValueError("expected one run in the progress file")
                run_id = identity
                if event.get("event") == "modal-plan":
                    selection = event.get("selection_sha256")
                if event.get("event") == "modal-terminal":
                    elapsed = event.get("elapsed_ms")
                    if type(elapsed) is int and elapsed >= 0:
                        vm_elapsed = elapsed
                stage = event.get("stage")
                elapsed = event.get("elapsed_ms")
                if (
                    type(retained_bytes := event.get("retained_bytes")) is int
                    and retained_bytes >= 0
                ):
                    retained = max(retained or 0, retained_bytes)
                if type(stage) is str and type(elapsed) is int and elapsed >= 0:
                    stages[stage] = max(stages.get(stage, 0), elapsed)
        if run_id is None or not (stages or retained is not None or vm_elapsed is not None):
            raise ValueError("no usable measurements")
    except (OSError, ValueError) as error:
        raise RequestError(f"Cannot read progress sample {path}: {error}") from error
    return {
        "run_id": run_id,
        "selection_sha256": selection,
        "observed_stages": len(stages),
        "longest_observed_stage_ms": max(stages.values(), default=None),
        "observed_stage_ms": sum(stages.values()) if stages else None,
        "observed_vm_ms": vm_elapsed,
        "observed_peak_retained_bytes": retained,
    }


def price(rates: dict[str, Any], *, cpu: float, memory_mib: int, milliseconds: int) -> str:
    """Model the selected limits and time at operator-supplied rates."""
    fields = ("cpu_usd_per_core_hour", "memory_usd_per_gib_hour")
    if set(rates) != set(fields):
        raise RequestError("Select exactly the CPU and memory hourly rates")
    try:
        core, gib = (Decimal(str(rates[name])) for name in fields)
    except InvalidOperation as error:
        raise RequestError("Rates must be decimal numbers") from error
    if any(not rate.is_finite() or not 0 <= rate <= 1_000_000 for rate in (core, gib)):
        raise RequestError("Rates must be finite nonnegative USD per unit-hour")
    cost = (Decimal(str(cpu)) * core + Decimal(memory_mib) / 1024 * gib) * milliseconds / 3600000
    return str(cost.quantize(Decimal("0.000001"), rounding="ROUND_CEILING"))
