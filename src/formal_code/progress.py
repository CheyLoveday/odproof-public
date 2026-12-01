"""Display diagnostics from the existing verifier event stream."""

from __future__ import annotations

import json
import sys
import time
from dataclasses import asdict
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from formal_code.modal_run import ModalOptions
    from formal_code.native import Allocation


def _size(value: int | None) -> str:
    if value is None:
        return "unknown"
    for factor, unit in ((1024**3, "GiB"), (1024**2, "MiB"), (1024, "KiB")):
        if value >= factor:
            whole, tenth = divmod((10 * value + factor // 2) // factor, 10)
            return f"{whole}.{tenth} {unit}"
    return f"{value} B"


def _seconds(value: int | None) -> str:
    return "unknown" if value is None else f"{value / 1000:.1f}s"


def _count(value: object) -> int | None:
    return value if type(value) is int and value >= 0 else None


class ProgressReporter:
    def __init__(
        self,
        run_id: str,
        allocation: Allocation,
        inspector_bytes: int,
        modal: ModalOptions | None,
        *,
        verbose: bool,
        json_output: bool,
    ) -> None:
        self.run_id = run_id
        self.allocation = allocation
        self.inspector_bytes = inspector_bytes
        self.modal = modal
        self.verbose = verbose
        self.json_output = json_output
        self.warnings: dict[tuple[str | None, str], int] = {}
        self.vm_started: float | None = None
        self.connected = True
        self.resources: dict[str, object] = {
            "native": {**asdict(allocation), "inspector_bytes": inspector_bytes},
            "modal": (
                {
                    "timeout_seconds": modal.timeout_seconds,
                    "cpu_request_millicores": int(1000 * modal.cpu_request),
                    "cpu_limit_millicores": int(1000 * modal.cpu_limit),
                    "memory_request_mib": modal.memory_request_mib,
                    "memory_limit_mib": modal.memory_limit_mib,
                    "domain_memory_bytes": modal.domain_memory_bytes,
                    "domain_processes": modal.domain_processes,
                    "supervisor_processes": modal.supervisor_processes,
                }
                if modal is not None
                else None
            ),
        }

    def _emit(self, message: str, event: dict[str, object]) -> None:
        if self.connected:
            try:
                print(
                    json.dumps({"kind": "NATIVE_PROGRESS_V1", "run_id": self.run_id, **event})
                    if self.json_output
                    else message,
                    file=sys.stderr,
                    flush=True,
                )
            except (OSError, ValueError):
                self.connected = False

    def selection(self) -> None:
        a = self.allocation
        message = (
            f"Run {self.run_id}  native stage memory {_size(a.memory_bytes)}"
            f" + supervisor reserve {_size(a.supervisor_reserve_bytes)}, {a.processes} tasks,"
            f" CPU {a.cpu_quota_us}/{a.cpu_period_us} us, wall {a.wall_seconds:g}s,"
            f" logs {_size(a.log_bytes)} per stage, inspector {_size(self.inspector_bytes)},"
            f" retained storage {_size(a.storage_bytes)}"
        )
        m = self.modal
        if m is not None:
            message += (
                f"\nModal VM  lifetime {m.timeout_seconds}s, memory request/limit"
                f" {m.memory_request_mib}/{m.memory_limit_mib} MiB, CPU request/limit"
                f" {int(1000 * m.cpu_request)}/{int(1000 * m.cpu_limit)} millicores,"
                f" native domain {_size(m.domain_memory_bytes)} and {m.domain_processes} tasks,"
                f" supervisor {m.supervisor_processes} tasks"
            )
        self._emit(message, {"event": "resource-selection", "resource_selection": self.resources})
        if m is not None and a.wall_seconds > m.timeout_seconds:
            message = "The selected stage wall limit meets or exceeds the entire Modal VM lifetime"
            self._emit("WARNING  " + message, {"event": "warning", "message": message})

    def _near_limit(
        self, stage: str | None, name: str, observed: int | None, limit: int, unit: str
    ) -> None:
        if observed is None or limit <= 0:
            return
        threshold = next(
            (level for level in (100, 98, 90, 75) if 100 * observed >= level * limit), 0
        )
        key = (stage, name)
        if threshold > self.warnings.get(key, 0):
            self.warnings[key] = threshold
            prefix = stage + "  " if stage else ""
            self._emit(
                f"WARNING  {prefix}{name} reached {threshold}% of selected limit"
                f" ({observed}/{limit} {unit})",
                {
                    "event": "warning",
                    "stage": stage,
                    "resource": name,
                    "threshold_percent": threshold,
                    "observed": observed,
                    "limit": limit,
                    "unit": unit,
                },
            )

    def event(self, line: str) -> None:
        if not self.connected:
            return
        try:
            row: dict[str, Any] = json.loads(line)
        except ValueError:
            return
        if (
            type(row) is not dict
            or row.get("kind") != "NATIVE_PROGRESS_V1"
            or row.get("run_id") != self.run_id
        ):
            return
        m = self.modal
        if row.get("event") in {"modal-plan", "modal-dispatched", "modal-terminal"}:
            if self.json_output:
                self._emit("", row)
            return
        if row.get("event") == "modal-work-window":
            remaining = _count(row.get("remaining_seconds"))
            if m is not None and remaining is not None:
                message = f"{remaining}s of usable work time remain on the original lease"
                wall = self.allocation.wall_seconds
                if (
                    wall < m.timeout_seconds and remaining < wall
                ) or 4 * remaining <= m.timeout_seconds:
                    message = "WARNING  " + message
                self._emit(message, row)
            return
        if (
            row.get("event") == "modal-created"
            and m is not None
            and isinstance(row.get("sandbox_id"), str)
        ):
            started = _count(row.get("creation_elapsed_ms")) or 0
            self.vm_started = time.monotonic() - started / 1000
            self._emit(f"Run {self.run_id}  Modal VM {row['sandbox_id']} created", row)
        if self.vm_started is not None and m is not None:
            self._near_limit(
                None,
                "Modal lifetime since creation request",
                int((time.monotonic() - self.vm_started) * 1000),
                m.timeout_seconds * 1000,
                "ms",
            )
        stage = row.get("stage")
        if type(stage) is not str:
            return
        a = self.allocation
        elapsed = _count(row.get("elapsed_ms"))
        cpu = _count(row.get("cpu_ms"))
        memory = _count(row.get("memory_bytes"))
        peak = _count(row.get("memory_peak_bytes"))
        tasks = _count(row.get("tasks"))
        logs = _count(row.get("log_bytes"))
        storage = _count(row.get("retained_bytes"))
        storage_limit = _count(row.get("retained_limit_bytes")) or a.storage_bytes
        inspector = _count(row.get("inspector_output_bytes"))
        artifact = row.get("last_artifact") or "-"
        terminal = row.get("event") == "stage-finished"
        terminal_problem = terminal and (
            row.get("complete") is not True
            or row.get("cleanup_confirmed") is not True
            or row.get("returncode") != 0
            or bool(row.get("reason"))
        )
        if self.verbose or self.json_output or terminal_problem:
            state = "running"
            if terminal:
                cleanup = "CONFIRMED" if row.get("cleanup_confirmed") is True else "UNKNOWN"
                state = f"finished, exit {row.get('returncode')}, cleanup {cleanup}"
            message = (
                f"{stage}  {state}  wall {_seconds(elapsed)}  CPU {_seconds(cpu)}"
                f"  memory {_size(memory)} (peak {_size(peak)}) / {_size(a.memory_bytes)}"
                f"  tasks {tasks if tasks is not None else 'unknown'}/{a.processes}"
                f"  logs {_size(logs)}/{_size(a.log_bytes)}"
                f"  retained {_size(storage)}/{_size(storage_limit)}  last artifact {artifact}"
            )
            if inspector is not None:
                message += f"  inspector {_size(inspector)}/{_size(self.inspector_bytes)}"
            if row.get("reason"):
                message += f"  {row['reason']}"
            self._emit(message, row)
        self._near_limit(stage, "stage wall", elapsed, int(a.wall_seconds * 1000), "ms")
        self._near_limit(
            stage,
            "stage memory peak",
            peak if peak is not None else memory,
            a.memory_bytes,
            "bytes",
        )
        self._near_limit(stage, "stage tasks", tasks, a.processes, "tasks")
        self._near_limit(stage, "stage logs", logs, a.log_bytes, "bytes")
        self._near_limit(stage, "inspector output", inspector, self.inspector_bytes, "bytes")
        self._near_limit(None, "retained storage", storage, storage_limit, "bytes")
        if cpu is not None and elapsed is not None and elapsed >= 1000:
            self._near_limit(
                stage,
                "stage mean CPU",
                cpu * 1000 // elapsed,
                a.cpu_quota_us * 1000 // a.cpu_period_us,
                "millicores",
            )
        if m is not None:
            self._near_limit(
                None,
                "native domain memory",
                _count(row.get("domain_memory_bytes")),
                m.domain_memory_bytes,
                "bytes",
            )
            self._near_limit(
                None,
                "native domain tasks",
                _count(row.get("domain_tasks")),
                m.domain_processes,
                "tasks",
            )
            self._near_limit(
                None,
                "supervisor tasks",
                _count(row.get("supervisor_tasks")),
                m.supervisor_processes,
                "tasks",
            )
