"""One explicit Modal VM transport; no provider imports/effects until selected.

The native verifier remains the only proof engine. Normal collection reads two
bounded control records from a committed Volume, never downloads proof exports.
"""

from __future__ import annotations

import fcntl
import hashlib
import importlib
import importlib.metadata
import io
import json
import math
import os
import re
import secrets
import shlex
import tarfile
import tempfile
import time
from collections.abc import Callable
from dataclasses import asdict, dataclass, replace
from decimal import ROUND_CEILING, Decimal, InvalidOperation
from pathlib import Path
from typing import Any, cast

from formal_code import evidence, focused, planning, report, source, verify
from formal_code.checkers import CHECKERS, NANODA_BINARY_NAME
from formal_code.config import discover
from formal_code.native import Allocation, NativeError

_CONTROL_BYTES = 16 * 1024**2
_MODAL_SDK_VERSION = "1.6.4"
_ID = re.compile(r"[0-9a-f]{32}\Z")
_NAME = re.compile(r"[a-zA-Z0-9][a-zA-Z0-9_.-]{0,63}\Z")


def _matches(value: object, pattern: str) -> bool:
    return type(value) is str and re.fullmatch(pattern, value) is not None


@dataclass(frozen=True, slots=True)
class ModalOptions:
    app: str
    image: str
    volume: str
    create_volume: bool = False
    timeout_seconds: int = 1200
    cpu_request: float = 1.0
    cpu_limit: float = 2.0
    # A VM's physical RAM follows its request. A larger hard limit alone does
    # not establish room for the native leaf and the supervisor reserve.
    memory_request_mib: int = 16384
    memory_limit_mib: int = 16384
    domain_memory_bytes: int = 12 * 1024**3
    domain_processes: int = 512
    supervisor_processes: int = 128
    environment_archive: str | None = None

    def __post_init__(self) -> None:
        if not _matches(self.app, _NAME.pattern) or not (
            _matches(self.volume, _NAME.pattern) or _matches(self.volume, r"id:vo-[a-zA-Z0-9]+")
        ):
            raise verify.RequestError("Select an explicit Modal app and Volume name or id:vo-…")
        if type(self.image) is not str or re.fullmatch(r"im-[a-zA-Z0-9]+", self.image) is None:
            raise verify.RequestError(
                "Select an existing immutable Modal image ID; no implicit build"
            )
        if type(self.create_volume) is not bool:
            raise verify.RequestError("Volume creation selection must be Boolean")
        if self.create_volume and self.volume.startswith("id:"):
            raise verify.RequestError("An immutable Volume ID cannot be used for creation")
        if self.environment_archive is not None and (
            self.create_volume
            or not _matches(
                self.environment_archive,
                r"[A-Za-z0-9][A-Za-z0-9_.-]*(?:/[A-Za-z0-9][A-Za-z0-9_.-]*)+@[0-9a-f]{64}",
            )
        ):
            raise verify.RequestError(
                "Select a prepared archive in an existing Volume as PREFIX@SHA256"
            )
        for value in (
            self.timeout_seconds,
            self.memory_request_mib,
            self.memory_limit_mib,
            self.domain_memory_bytes,
            self.domain_processes,
            self.supervisor_processes,
        ):
            if type(value) is not int or value <= 0:
                raise verify.RequestError("Positive finite Modal resource selections are required")
        if any(
            type(v) not in (int, float) or not math.isfinite(v)
            for v in (self.cpu_request, self.cpu_limit)
        ) or not (0 < self.cpu_request <= self.cpu_limit <= 64):
            raise verify.RequestError("Invalid Modal CPU request/limit")
        if self.memory_request_mib > self.memory_limit_mib:
            raise verify.RequestError("Modal memory request exceeds its limit")
        if self.domain_memory_bytes >= self.memory_limit_mib * 1024**2:
            raise verify.RequestError("Leave an explicit VM reserve outside the native domain")


def _json(value: object) -> bytes:
    return (
        json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"
    ).encode()


def _save(path: Path, value: object, *, exclusive: bool = False) -> None:
    if type(value) is dict and value.get("kind") == "MODAL_NATIVE_INTENT_V1":
        history = value.setdefault("history", [])
        history.append(
            {
                "state": value["state"],
                "observed_unix": time.time(),
                "sandbox_id": value.get("sandbox_id"),
                "vm_cleanup": value.get("vm_cleanup"),
            }
        )
    raw = _json(value)
    fd, name = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    temporary = Path(name)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        if exclusive:
            os.link(temporary, path, follow_symlinks=False)
        else:
            os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)
    _sync_directory(path.parent)


def _sync_directory(path: Path) -> None:
    descriptor = source._open_directory(path)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)


def _sdk() -> Any:
    try:
        if importlib.metadata.version("modal") != _MODAL_SDK_VERSION:
            raise verify.RequestError(f"This Modal route is pinned to modal=={_MODAL_SDK_VERSION}")
        return importlib.import_module("modal")
    except importlib.metadata.PackageNotFoundError as error:
        raise verify.RequestError(
            "Install odproof[modal] in the selected client environment"
        ) from error


def _add(archive: tarfile.TarFile, name: str, raw: bytes) -> None:
    item = tarfile.TarInfo(name)
    item.size, item.mode = len(raw), 0o600
    archive.addfile(item, io.BytesIO(raw))


def prepare(
    request: verify.VerificationRequest,
    options: ModalOptions,
    *,
    retained_export: Path | None = None,
    focused_checks: Path | None = None,
    repair_checks: list[dict[str, Any]] | None = None,
    keep_for_repair: bool = False,
) -> dict[str, Any]:
    """Freeze selected bytes before importing credentials, SDK or provider clients."""
    if options.timeout_seconds > 24 * 3600:
        raise verify.RequestError("The Modal Sandbox lifetime limit is 24 hours")
    if options.domain_memory_bytes >= options.memory_request_mib * 1024**2:
        raise verify.RequestError(
            "Leave an explicit reserve outside the native domain in the Modal memory request"
        )
    if (
        request.allocation.memory_bytes + request.allocation.supervisor_reserve_bytes
        > options.domain_memory_bytes
    ):
        raise verify.RequestError("Native memory/reserve exceeds the selected Modal domain")
    if request.allocation.processes + options.supervisor_processes > options.domain_processes:
        raise verify.RequestError(
            "Native tasks and explicit supervisor budget exceed the Modal domain"
        )
    cpu_limit_millicores = int(1000 * options.cpu_limit)
    if int(1000 * options.cpu_request) == 0:
        raise verify.RequestError("Select a Modal CPU request of at least one millicore")
    if (
        request.allocation.cpu_quota_us * 1000
        > cpu_limit_millicores * request.allocation.cpu_period_us
    ):
        raise verify.RequestError("Native CPU selection exceeds the Modal envelope")
    previous = (
        _select_retained_export(request, options, retained_export)
        if retained_export is not None
        else None
    )
    export_only = request.export_sha256 is not None
    checks = (
        planning.focused_selection(focused_checks)
        if focused_checks is not None
        else repair_checks or []
    )
    if keep_for_repair and (
        not checks or any("scratch" in check and "type_witnesses" not in check for check in checks)
    ):
        raise verify.RequestError(
            "Same-VM repair requires focused checks and frozen statement witnesses"
        )
    if checks and (
        export_only
        or request.reference is not None
        or request.claims is not None
        or request.targets
        or request.protected_definitions
        or request.dependency_protected_definitions
        or request.axiom_free_controls
        or request.independent_reference_layout
        or request.nanoda_binary is not None
    ):
        raise verify.RequestError(
            "Focused checks select a source project without independent comparison"
        )
    if checks:
        auxiliary = (
            *request.auxiliary_files,
            *(row["scratch"] for row in checks if "scratch" in row),
        )
        request = replace(request, auxiliary_files=tuple(dict.fromkeys(auxiliary)))
    frozen = verify._selected_export(request) if export_only and previous is None else None
    if export_only and options.environment_archive is not None:
        raise verify.RequestError("A frozen export needs no prepared source environment")
    if not export_only:
        verify._separate_paths(request)
    config = None if export_only else discover(request.project)
    reference_config = discover(request.reference) if request.reference is not None else None
    if (
        reference_config is not None
        and config is not None
        and (
            config.dependencies != reference_config.dependencies
            or (
                not request.independent_reference_layout
                and config.libraries != reference_config.libraries
            )
            or config.options != reference_config.options
            or config.toolchain != reference_config.toolchain
        )
    ):
        raise verify.RequestError("Candidate/reference configuration selections differ")
    if request.environment is not None and options.environment_archive is not None:
        raise verify.RequestError("Select one prepared VM environment")
    if bool(config is not None and config.dependencies) != (
        request.environment is not None or options.environment_archive is not None
    ):
        raise verify.RequestError("Dependency projects require a selected prepared VM environment")
    if request.environment is not None and not request.environment.is_absolute():
        raise verify.RequestError(
            "Modal --environment is an absolute prepared path in the selected image"
        )
    if request.cgroup_root is not None:
        raise verify.RequestError("The Modal worker prepares its own fresh delegated root")
    for values, label in [
        (request.targets, "targets"),
        (request.protected_definitions, "definitions"),
        (request.axiom_free_controls, "controls"),
        (request.dependency_protected_definitions, "dependency definitions"),
    ]:
        verify._names(values, label)
    if (
        request.reference is not None
        and not request.targets
        and not request.protected_definitions
        and request.claims is None
    ):
        raise verify.RequestError(
            "Comparison requires an independently selected target or definition"
        )
    if type(request.inspector_bytes) is not int or not 1 <= request.inspector_bytes <= min(
        1024**3, request.allocation.storage_bytes
    ):
        raise verify.RequestError(
            "Inspector capacity must fit its protocol and retained-storage selection"
        )
    run_id = secrets.token_hex(16) if request.run_id is None else request.run_id
    if type(run_id) is not str or _ID.fullmatch(run_id) is None:
        raise verify.RequestError("A 128-bit hexadecimal run identity is required")
    if previous is not None and run_id == previous["acquisition"]["run_id"]:
        raise verify.RequestError("Retained export reuse requires a fresh destination run ID")
    nanoda = request.nanoda_binary
    nanoda_bytes = nanoda.read() if nanoda is not None else None
    request.destination.mkdir(mode=0o700, exist_ok=False)
    candidate = reference = None
    files: dict[str, Path | bytes] = {}
    if config is not None:
        candidate = source.snapshot_project(
            request.project,
            request.destination / "candidate.tar",
            configuration=config,
            auxiliary_files=request.auxiliary_files,
        )
        files["candidate.tar"] = request.destination / "candidate.tar"
        if checks:
            owned = set(verify._owned_modules(config, candidate))
            bindings = {row.path: row.sha256 for row in candidate.files}
            for check in checks:
                if "module" in check and check["module"] not in owned:
                    raise verify.RequestError(
                        f"Focused module is outside the selected project: {check['module']}"
                    )
                if "scratch" in check and bindings.get(check["scratch"]) != check["sha256"]:
                    raise verify.RequestError(
                        f"Focused scratch differs from the reviewed hash: {check['scratch']}"
                    )
        if request.reference is not None:
            reference = source.snapshot_project(
                request.reference,
                request.destination / "reference.tar",
                configuration=reference_config or config,
                auxiliary_files=request.auxiliary_files,
            )
            files["reference.tar"] = request.destination / "reference.tar"
    if frozen is not None:
        export, size, digest = frozen
        retained = request.destination / verify._FROZEN_EXPORT_NAME
        verify._stream_copy_verified(export, retained, expected=(size, digest))
        retained.chmod(0o400)
        files[verify._FROZEN_EXPORT_NAME] = retained
    if nanoda_bytes is not None:
        files[NANODA_BINARY_NAME] = nanoda_bytes
    if request.claims is not None:
        if request.reference is None:
            raise verify.RequestError("Claim Closure requires an independently selected reference")
        plan = verify._read_plan(request.claims)
        files["claim-inputs/plan.json"] = plan.canonical_bytes
        for relative, _, raw in verify._reviewed_claim_artifacts(plan, request.claims.parent):
            files["claim-inputs/" + relative.as_posix()] = raw
    package = Path(__file__).resolve().parent
    for path in sorted(package.rglob("*")):
        if path.is_file() and (
            path.suffix in {".py", ".lean"} or path.name == "claim_contracts.json"
        ):
            files["runtime/formal_code/" + str(path.relative_to(package))] = path
    wire: dict[str, Any] = {
        "run_id": run_id,
        "candidate_snapshot": asdict(candidate) if candidate is not None else None,
        "reference_snapshot": asdict(reference) if reference is not None else None,
        "selection": {
            "allocation": asdict(request.allocation),
            "inspector_bytes": request.inspector_bytes,
            "targets": request.targets,
            "protected_definitions": request.protected_definitions,
            "axiom_free_controls": request.axiom_free_controls,
            "dependency_protected_definitions": request.dependency_protected_definitions,
            "auxiliary_files": request.auxiliary_files,
            "claims": request.claims is not None,
            **({"focused_checks": checks} if checks else {}),
            **({"keep_for_repair": True} if keep_for_repair else {}),
            **(
                {"independent_reference_layout": True}
                if request.independent_reference_layout
                else {}
            ),
            **({"export_sha256": frozen[2], "export_bytes": frozen[1]} if frozen else {}),
            **(
                {
                    "export_sha256": request.export_sha256,
                    "export_bytes": previous["bytes"],
                    "retained_export": previous,
                }
                if previous is not None
                else {}
            ),
            "environment": str(request.environment) if request.environment is not None else None,
            **({"nanoda_binary_sha256": nanoda.sha256} if nanoda is not None else {}),
            **(
                {"environment_archive": options.environment_archive}
                if options.environment_archive is not None
                else {}
            ),
        },
        "host": {
            "domain_memory_bytes": options.domain_memory_bytes,
            "domain_processes": options.domain_processes,
            "supervisor_processes": options.supervisor_processes,
            "supervisor_reserve_bytes": request.allocation.supervisor_reserve_bytes,
            "cpu_quota_us": request.allocation.cpu_quota_us,
            "cpu_period_us": request.allocation.cpu_period_us,
        },
        "files": {
            name: verify._digest(value)
            if isinstance(value, Path)
            else hashlib.sha256(value).hexdigest()
            for name, value in files.items()
        },
    }
    reviewed = {key: value for key, value in wire.items() if key != "run_id"}
    selection_sha256 = hashlib.sha256(
        _json({"inputs": reviewed, "modal": asdict(options)})
    ).hexdigest()
    wire["input_digest"] = hashlib.sha256(_json(wire)).hexdigest()
    bundle = request.destination / "input.tar"
    with tarfile.open(bundle, "x", format=tarfile.PAX_FORMAT) as archive:
        for name, value in sorted(files.items()):
            if isinstance(value, bytes):
                _add(archive, name, value)
            else:
                item = tarfile.TarInfo(name)
                item.size, item.mode = value.stat().st_size, 0o600
                with value.open("rb") as stream:
                    archive.addfile(item, stream)
        _add(archive, "wire.json", _json(wire))
    intent = {
        "kind": "MODAL_NATIVE_INTENT_V1",
        "run_id": run_id,
        "name": "odproof-" + run_id,
        "input_digest": wire["input_digest"],
        "bundle_sha256": verify._digest(bundle),
        "selection_sha256": selection_sha256,
        "options": asdict(options),
        "state": "PREPARED",
        "sandbox_id": None,
        "volume_id": None,
        "vm_cleanup": "UNKNOWN",
        "remote_prefix": "runs/" + run_id,
        **({"keep_for_repair": True} if keep_for_repair else {}),
        **(
            {
                "focused_checks": checks,
                "source_sha256": candidate.archive_sha256,
                "auxiliary_files": list(request.auxiliary_files),
            }
            if checks and candidate is not None
            else {}
        ),
        **({"retained_export": previous} if previous is not None else {}),
    }
    _save(request.destination / "intent.json", intent, exclusive=True)
    return intent


def preview(
    request: verify.VerificationRequest,
    options: ModalOptions,
    *,
    retained_export: Path | None = None,
    sample_path: Path | None = None,
    rates_path: Path | None = None,
    focused_checks: Path | None = None,
    campaign_budget: Path | None = None,
    keep_for_repair: bool = False,
) -> dict[str, Any]:
    """Exercise the actual packager in a disposable directory without provider access."""
    if request.export_sha256 is None:
        verify._separate_paths(request)
    if request.destination.exists() or request.destination.is_symlink():
        raise verify.RequestError("Select a new result directory")
    with tempfile.TemporaryDirectory(prefix="odproof-preview-") as temporary:
        staged = replace(request, destination=Path(temporary) / "result")
        intent = prepare(
            staged,
            options,
            retained_export=retained_export,
            focused_checks=focused_checks,
            keep_for_repair=keep_for_repair,
        )
        with tarfile.open(staged.destination / "input.tar", "r:") as bundle:
            entry = bundle.extractfile("wire.json")
            if entry is None:
                raise NativeError("Prepared bundle lacks its input record")
            with entry:
                wire = json.load(entry)
        inputs = {
            role: {
                "files": len(frozen["files"]),
                "lean_files": sum(row["path"].endswith(".lean") for row in frozen["files"]),
                "source_bytes": sum(row["size"] for row in frozen["files"]),
            }
            for role in ("candidate", "reference")
            if (frozen := wire[role + "_snapshot"]) is not None
        }
        uploaded = (staged.destination / "input.tar").stat().st_size
    warnings = []
    try:
        installed = importlib.metadata.version("modal")
    except importlib.metadata.PackageNotFoundError:
        installed = None
        warnings.append("Install odproof[modal] in the client environment before submission.")
    if installed is not None and installed != _MODAL_SDK_VERSION:
        raise verify.RequestError(f"This Modal route is pinned to modal=={_MODAL_SDK_VERSION}")
    report: dict[str, Any] = {
        "operation": "modal-preview",
        "selection_sha256": intent["selection_sha256"],
        "bundle_sha256": intent["bundle_sha256"],
        "bundle_bytes": uploaded,
        "source_inventory": inputs,
        "native_allocation": asdict(request.allocation),
        "modal_allocation": asdict(options),
        "warnings": warnings,
    }
    if checks := wire["selection"].get("focused_checks"):
        report["focused_checks"] = checks
        report["scope"] = focused.SCOPE
    sample = planning.observations(sample_path) if sample_path is not None else None
    if sample is not None:
        report["observed_sample"] = sample
        if sample["selection_sha256"] != intent["selection_sha256"]:
            warnings.append("The progress sample comes from a different or unidentified selection.")
        for key, limit, resource in (
            ("observed_vm_ms", options.timeout_seconds * 1000, "VM lifetime"),
            ("observed_stage_ms", options.timeout_seconds * 1000, "VM lifetime"),
            ("longest_observed_stage_ms", request.allocation.wall_seconds * 1000, "stage time"),
            ("observed_peak_retained_bytes", request.allocation.storage_bytes, "retained bytes"),
        ):
            if sample[key] is not None and sample[key] >= limit:
                warnings.append(f"Previous {key} reached or exceeded the selected {resource}.")
    else:
        warnings.append("Runtime and output size are unmeasured. Source bytes describe inputs.")
    if rates_path is not None:
        rates = planning.read_object(rates_path)
        cost_ms = None
        if sample is not None:
            cost_ms = sample["observed_vm_ms"]
            if cost_ms is None:
                cost_ms = sample["observed_stage_ms"]
        amounts = {
            "compute_full_allocation_usd": options.timeout_seconds * 1000,
            "compute_at_observed_duration_usd": cost_ms,
        }
        report["cost_scenarios"] = {
            name: planning.price(
                rates, cpu=options.cpu_limit, memory_mib=options.memory_limit_mib, milliseconds=ms
            )
            for name, ms in amounts.items()
            if ms is not None
        }
    if campaign_budget is not None:
        ceiling, compute, other, ledger, digest = _campaign_quote(campaign_budget, options)
        state = _campaign_state(ledger, digest)
        exposed = _campaign_exposure(state)
        report["campaign_snapshot"] = {
            "ceiling_usd": str(ceiling),
            "committed_or_reserved_usd": str(exposed),
            "compute_reserved_usd": str(compute),
            "other_reserved_usd": str(other),
            "fits_at_preview": exposed + compute + other <= ceiling,
        }
        if exposed + compute + other > ceiling:
            warnings.append("The selected envelope would exceed the campaign at this snapshot.")
    return report


def _upload_path(intent: dict[str, Any]) -> str:
    if intent.get("parent_run_id"):
        return f"/tmp/odproof-repair-{intent['run_id']}.tar"
    return "/tmp/odproof-input.tar"


def _bootstrap(intent: dict[str, Any]) -> str:
    root = "/opt/odproof/" + intent["run_id"]
    # Only controller-selected trusted package bytes are executed. Candidate
    # archives stay opaque until the shared source decoder handles them as data.
    return f"""import hashlib,json,pathlib,sys,tarfile
p=pathlib.Path({_upload_path(intent)!r})
with p.open('rb') as stream:
    if hashlib.file_digest(stream,'sha256').hexdigest()!={intent["bundle_sha256"]!r}:
        raise RuntimeError('Uploaded bundle differs from the controller-selected bytes')
r=pathlib.Path({root!r})
r.mkdir(parents=True,exist_ok=False)
with tarfile.open(p) as archive:
    entries=archive.getmembers()
    if any(not row.isfile() or pathlib.PurePosixPath(row.name).is_absolute() or '..' in pathlib.PurePosixPath(row.name).parts for row in entries):
        raise RuntimeError('Unsafe trusted bundle member')
    if len(entries)!=len(set(row.name for row in entries)):
        raise RuntimeError('Duplicate trusted bundle member')
    archive.extractall(r,filter='data')
wire=json.loads((r/'wire.json').read_bytes())
if set(row.name for row in entries)!=set(wire['files'])|{{'wire.json'}}:
    raise RuntimeError('Trusted package membership differs')
for name,expected in wire['files'].items():
    with (r/name).open('rb') as stream:
        if hashlib.file_digest(stream,'sha256').hexdigest()!=expected:
            raise RuntimeError('Trusted package file differs: '+name)
wire['dispatch_nonce']={intent.get("dispatch_nonce")!r}
wire['expected_tools']={intent.get("expected_tools", {})!r}
(r/'wire.json').write_text(json.dumps(wire))
sys.path.insert(0,str(r/'runtime'))
from formal_code.modal_worker import main
raise SystemExit(main(r, work_deadline={intent.get("work_deadline_unix")!r},
                      work_seconds={intent.get("dispatch_work_seconds")!r},
                      repair={intent.get("repair_context")!r}))
"""


def _lease_elapsed(started: float, requested: float) -> float:
    # Wall time includes controller sleep, and monotonic time covers wall-clock rollback.
    return max(0.0, time.time() - started, time.monotonic() - requested)


def _read(volume: Any, name: str) -> bytes:
    raw = bytearray()
    for chunk in volume.read_file(name):
        raw.extend(chunk)
        if len(raw) > _CONTROL_BYTES:
            raise NativeError("Modal control record exceeds its fixed 16-MiB protocol allowance")
    return bytes(raw)


def _control(raw: bytes) -> dict[str, Any]:
    if not 0 < len(raw) <= _CONTROL_BYTES:
        raise NativeError("Missing or oversized Modal control record")
    value = json.loads(
        raw, object_pairs_hook=evidence._pairs, parse_constant=evidence._reject_constant
    )
    if type(value) is not dict:
        raise NativeError("Closed Modal object required")
    return cast(dict[str, Any], value)


def _local_control(path: Path) -> dict[str, Any]:
    with path.open("rb") as stream:
        return _control(stream.read(_CONTROL_BYTES + 1))


def _intent_options(intent: dict[str, Any]) -> ModalOptions:
    """Validate retained ownership data before any SDK or termination effect."""
    if (
        not {
            "kind",
            "run_id",
            "name",
            "remote_prefix",
            "input_digest",
            "bundle_sha256",
            "options",
            "state",
            "sandbox_id",
            "volume_id",
            "vm_cleanup",
        }
        <= intent.keys()
        or intent.get("kind") != "MODAL_NATIVE_INTENT_V1"
        or not _matches(intent.get("run_id"), r"[0-9a-f]{32}")
        or intent.get("name") != "odproof-" + intent["run_id"]
        or (
            intent.get("parent_run_id") is not None
            and not _matches(intent["parent_run_id"], _ID.pattern)
        )
        or intent.get("remote_prefix")
        != (
            f"runs/{intent['parent_run_id']}/repair-{intent['run_id']}"
            if intent.get("parent_run_id")
            else "runs/" + intent["run_id"]
        )
        or not _matches(intent.get("input_digest"), r"[0-9a-f]{64}")
        or not _matches(intent.get("bundle_sha256"), r"[0-9a-f]{64}")
        or type(intent.get("vm_cleanup")) is not str
        or intent["vm_cleanup"] not in {"CONFIRMED", "UNKNOWN"}
        or (
            intent.get("sandbox_id") is not None
            and not _matches(intent["sandbox_id"], r"sb-[a-zA-Z0-9]+")
        )
        or (
            intent.get("volume_id") is not None
            and not _matches(intent["volume_id"], r"vo-[a-zA-Z0-9]+")
        )
    ):
        raise NativeError("A retained exact Modal intent is required")
    if "focused_checks" in intent and (
        planning.focused_order(intent["focused_checks"]) != intent["focused_checks"]
        or not _matches(intent.get("source_sha256"), r"[0-9a-f]{64}")
    ):
        raise NativeError("Malformed retained focused selection")
    try:
        if type(intent["options"]) is not dict:
            raise TypeError("Options must be an object")
        options = ModalOptions(**intent["options"])
        if (
            options.volume.startswith("id:")
            and intent["volume_id"] is not None
            and options.volume != "id:" + intent["volume_id"]
        ):
            raise NativeError("Retained intent differs from the selected immutable Volume ID")
        return options
    except (TypeError, KeyError, verify.RequestError) as error:
        raise NativeError("Invalid retained Modal options") from error


def _validate_focused(receipt: dict[str, Any], intent: dict[str, Any]) -> None:
    summary = receipt["focused"]
    if receipt["native"] is not None:
        raise NativeError("Focused evidence cannot carry a strict verification result")
    if summary is None:
        if receipt["remote_validation"] != "INCOMPLETE":
            raise NativeError("Focused result is missing")
        return
    if (
        type(summary) is not dict
        or set(summary)
        != {
            "scope",
            "run_id",
            "source_sha256",
            "checks",
            "cleanup",
            "exit_code",
            "retained_bytes",
            "result_sha256",
            "predecessor",
        }
        or summary["scope"] != focused.SCOPE
        or summary["run_id"] != intent["run_id"]
        or summary["source_sha256"] != intent["source_sha256"]
        or summary["predecessor"] != (intent.get("repair_context") or {}).get("predecessor")
        or summary["cleanup"] not in ("CONFIRMED", "UNKNOWN")
        or type(summary["retained_bytes"]) is not int
        or summary["retained_bytes"] < 0
        or not _matches(summary["result_sha256"], r"[0-9a-f]{64}")
        or type(summary["checks"]) is not list
        or len(summary["checks"]) != len(intent["focused_checks"])
    ):
        raise NativeError("Focused receipt differs from the reviewed revision")
    statuses: dict[str, str] = {}
    for expected, observed in zip(intent["focused_checks"], summary["checks"], strict=True):
        identity = expected["id"]
        blocked = [dep for dep in expected["requires"] if statuses[dep] != "PASS"]
        stages = (
            [f"build-{identity}"]
            if "module" in expected
            else [f"scratch-{identity}", f"axioms-{identity}"]
        )
        if (
            type(observed) is not dict
            or set(observed)
            != {
                "id",
                "status",
                "blocked_by",
                "stages",
                "returncode",
                "cleanup_confirmed",
                "diagnostic",
                "axioms",
            }
            or observed["id"] != identity
            or observed["status"] not in ("PASS", "FAIL", "BLOCKED", "UNSTARTED", "INCOMPLETE")
            or observed["blocked_by"] != blocked
            or (observed["status"] == "BLOCKED") != bool(blocked)
            or type(observed["stages"]) is not list
            or observed["stages"] != stages[: len(observed["stages"])]
            or (observed["status"] in ("BLOCKED", "UNSTARTED") and observed["stages"])
            or (observed["returncode"] is not None and type(observed["returncode"]) is not int)
            or (
                observed["cleanup_confirmed"] is not None
                and type(observed["cleanup_confirmed"]) is not bool
            )
            or (observed["diagnostic"] is not None and type(observed["diagnostic"]) is not str)
            or (observed["cleanup_confirmed"] is False and summary["cleanup"] == "CONFIRMED")
        ):
            raise NativeError("Malformed focused check observation")
        actual = observed["axioms"]
        roots = expected.get("axioms", {})
        if actual is not None and (
            type(actual) is not dict
            or not roots
            or set(actual) != set(roots)
            or any(
                type(names) is not list or any(type(name) is not str for name in names)
                for names in actual.values()
            )
            or observed["stages"] != stages
            or observed["returncode"] != 0
        ):
            raise NativeError("Focused receipt has malformed axiom readback")
        if observed["status"] == "PASS" and (
            observed["stages"] != stages
            or observed["returncode"] != 0
            or observed["cleanup_confirmed"] is not True
            or (
                roots
                and (
                    actual is None
                    or any(
                        "sorryAx" in names or not set(names) <= set(roots[root])
                        for root, names in actual.items()
                    )
                )
            )
        ):
            raise NativeError("Focused success lacks the selected check evidence")
        statuses[identity] = observed["status"]
    clean = summary["cleanup"] == "CONFIRMED"
    selected_exit = (
        0
        if clean and all(s == "PASS" for s in statuses.values())
        else (1 if "FAIL" in statuses.values() else 3)
    )
    if (
        type(summary["exit_code"]) is not int
        or summary["exit_code"] != selected_exit
        or (receipt["remote_validation"] == "VERIFIED" and (not clean or receipt["errors"]))
    ):
        raise NativeError("Focused outcome differs from its checked records")


def _validate_receipt(receipt: dict[str, Any], intent: dict[str, Any] | None = None) -> None:
    if (
        intent is not None
        and "dispatch_nonce" in intent
        and receipt.get("dispatch_nonce") != intent["dispatch_nonce"]
    ):
        raise NativeError("Committed receipt belongs to a different dispatch")
    required = {
        "kind",
        "run_id",
        "input_digest",
        "native",
        "remote_validation",
        "errors",
        "consumer_acceptance",
    }
    if (
        not required <= receipt.keys()
        or receipt.keys()
        - required
        - {"published_claim_assessment_sha256", "focused", "dispatch_nonce"}
        or ("dispatch_nonce" in receipt and not _matches(receipt["dispatch_nonce"], _ID.pattern))
        or type(receipt["remote_validation"]) is not str
        or receipt["remote_validation"] not in {"VERIFIED", "INCOMPLETE"}
        or receipt["consumer_acceptance"] != "NOT_ASSERTED"
        or type(receipt["errors"]) is not list
        or any(type(e) is not str for e in receipt["errors"])
    ):
        raise NativeError("Malformed Modal verification receipt")
    if intent is not None and intent.get("focused_checks"):
        if (
            set(receipt) - {"dispatch_nonce"} != required | {"focused"}
            or receipt["kind"] != focused.RECEIPT_KIND
        ):
            raise NativeError("Expected a focused receipt for this run")
        _validate_focused(receipt, intent)
        return
    if "focused" in receipt or receipt["kind"] != "MODAL_NATIVE_RECEIPT_V1":
        raise NativeError("Strict inspection requires a native verification receipt")
    published = receipt.get("published_claim_assessment_sha256")
    if published is not None and (
        type(published) is not str or re.fullmatch(r"[0-9a-f]{64}", published) is None
    ):
        raise NativeError("Invalid published claim identity")
    native = receipt["native"]
    if native is None:
        if receipt["remote_validation"] == "VERIFIED":
            raise NativeError("Remote validation has no native result")
        return
    native_fields = {
        "verification",
        "comparison",
        "cleanup",
        "overall",
        "reason",
        "claim_disposition",
        "exit_code",
        "request_sha256",
        "result_sha256",
        "checker_outcomes",
    }
    if (
        type(native) is not dict
        or not native_fields <= native.keys()
        or native.keys() - native_fields - {"assurance_status", "scope"}
    ):
        raise NativeError("Closed native observation required")
    if (
        any(
            type(native[key]) is not str or native[key] not in {"PASS", "FAIL", "INCOMPLETE"}
            for key in ("verification", "overall")
        )
        or type(native["exit_code"]) is not int
        or native["exit_code"] not in {0, 1, 3}
        or type(native["comparison"]) is not str
        or native["comparison"] not in {"PASS", "FAIL", "INCOMPLETE", "NOT_REQUESTED"}
        or type(native["cleanup"]) is not str
        or native["cleanup"] not in {"CONFIRMED", "UNKNOWN"}
        or type(native["reason"]) is not str
        or native.get("assurance_status", "INCOMPLETE") != "INCOMPLETE"
        or (
            native["claim_disposition"] is not None
            and (
                type(native["claim_disposition"]) is not str
                or native["claim_disposition"] not in {"MET", "NOT_MET", "INCOMPLETE", "UNKNOWN"}
            )
        )
    ):
        raise NativeError("Invalid native verdict types")
    for key in ("request_sha256", "result_sha256"):
        if type(native[key]) is not str or re.fullmatch(r"[0-9a-f]{64}", native[key]) is None:
            raise NativeError("Invalid native evidence identity")
    if "scope" in native and (
        native["scope"] != "EXPORT_VERIFIED"
        or native["comparison"] != "NOT_REQUESTED"
        or native["claim_disposition"] is not None
    ):
        raise NativeError("Invalid export-only scope in the retained Modal receipt")
    rows = native["checker_outcomes"]
    if type(rows) is not list:
        raise NativeError("Individual checker observations required")
    names = []
    for row in rows:
        if (
            type(row) is not dict
            or set(row) != {"name", "returncode", "complete", "cleanup_confirmed", "stage"}
            or type(row["name"]) is not str
            or row["name"] not in CHECKERS
            or (row["returncode"] is not None and type(row["returncode"]) is not int)
            or type(row["complete"]) is not bool
            or type(row["cleanup_confirmed"]) is not bool
            or type(row["stage"]) is not str
        ):
            raise NativeError("Malformed individual checker observation")
        names.append(row["name"])
    if len(set(names)) != len(names):
        raise NativeError("Duplicate checker observation")
    if native["overall"] == "PASS" and (
        set(names) != set(CHECKERS)
        or any(
            row["returncode"] != 0
            or row["complete"] is not True
            or row["cleanup_confirmed"] is not True
            or row["stage"] != "PASS"
            for row in rows
        )
        or native["overall"] != "PASS"
        or native["verification"] != "PASS"
        or native["comparison"] not in {"PASS", "NOT_REQUESTED"}
        or native["cleanup"] != "CONFIRMED"
    ):
        raise NativeError("Advertised success lacks complete native checker evidence")
    if native["exit_code"] == 0 and (
        native["overall"] != "PASS"
        or receipt["remote_validation"] != "VERIFIED"
        or receipt["errors"]
        or native["claim_disposition"] not in {None, "MET"}
        or (native["claim_disposition"] == "MET" and published is None)
    ):
        raise NativeError("Successful exit lacks validated result or published claims")
    if native["exit_code"] == 1 and (
        native["overall"] != "FAIL" and native["claim_disposition"] != "NOT_MET"
    ):
        raise NativeError("Negative exit lacks a confirmed native or claim finding")


def _validated_remote(
    intent: dict[str, Any], volume: Any, *, expected_sha256: str | None = None
) -> dict[str, Any]:
    prefix = intent["remote_prefix"]
    marker_raw = _read(volume, prefix + "/complete.json")
    raw = _read(volume, prefix + "/receipt.json")
    marker, receipt = _control(marker_raw), _control(raw)
    _validate_receipt(receipt, intent)
    if (
        set(marker) != {"run_id", "input_digest", "receipt_sha256"}
        or marker["run_id"] != intent["run_id"]
        or marker["input_digest"] != intent["input_digest"]
        or marker["receipt_sha256"] != hashlib.sha256(raw).hexdigest()
        or (expected_sha256 is not None and marker["receipt_sha256"] != expected_sha256)
        or receipt.get("run_id") != intent["run_id"]
        or receipt.get("input_digest") != intent["input_digest"]
    ):
        raise NativeError("Committed Modal receipt differs from the independently frozen run")
    return receipt


def _retain_control(path: Path, value: dict[str, Any]) -> None:
    try:
        with path.open("rb") as stream:
            if stream.read(_CONTROL_BYTES + 1) != _json(value):
                raise NativeError(f"Retained {path.name} differs from committed evidence")
    except FileNotFoundError:
        _save(path, value, exclusive=True)
    else:
        # The prior controller may have stopped just after linking this file.
        _sync_directory(path.parent)


def _retain_stream(
    volume: Any, remote: str, local: Path, expected_sha256: str, allowance: int
) -> int:
    try:
        with local.open("rb") as stream:
            size = os.fstat(stream.fileno()).st_size
            if (
                size > allowance
                or hashlib.file_digest(stream, "sha256").hexdigest() != expected_sha256
            ):
                raise NativeError(f"Retained {local.name} differs from the selected stage")
    except FileNotFoundError:
        fd, name = tempfile.mkstemp(prefix=f".{local.name}.", dir=local.parent)
        pending = Path(name)
        try:
            size = 0
            digest = hashlib.sha256()
            with os.fdopen(fd, "wb") as stream:
                chunks = iter(volume.read_file(remote))
                try:
                    for chunk in chunks:
                        size += len(chunk)
                        if size > allowance:
                            raise NativeError(f"Remote {local.name} exceeds the recorded log size")
                        digest.update(chunk)
                        stream.write(chunk)
                finally:
                    if close := getattr(chunks, "close", None):
                        close()
                if digest.hexdigest() != expected_sha256:
                    raise NativeError(f"Remote {local.name} differs from the selected stage")
                stream.flush()
                os.fsync(stream.fileno())
            os.link(pending, local, follow_symlinks=False)
        finally:
            pending.unlink(missing_ok=True)
    _sync_directory(local.parent)
    return size


def _collect_stage_logs(
    destination: Path,
    intent: dict[str, Any],
    volume: Any,
    receipt: dict[str, Any],
    stage: str,
) -> str:
    native = receipt["native"]
    result_kind = "NATIVE_VERIFICATION_RESULT_V1"
    if "focused" in receipt:
        native = receipt["focused"]
        result_kind = focused.RESULT_KIND
    if receipt["remote_validation"] != "VERIFIED" or type(native) is not dict:
        raise NativeError("Stage log collection requires a remotely validated native result")
    remote = intent["remote_prefix"] + "/context/result"
    raw = _read(volume, remote + "/result.json")
    result_digest = hashlib.sha256(raw).hexdigest()
    result = _control(raw)
    if (
        result_digest != native["result_sha256"]
        or result.get("kind") != result_kind
        or result.get("run_id") != intent["run_id"]
        or type(result.get("stages")) is not list
    ):
        raise NativeError("Stage logs are not bound to the committed native result")
    matches = [
        (index, row)
        for index, row in enumerate(result["stages"])
        if type(row) is dict and row.get("name") == stage
    ]
    if len(matches) != 1:
        raise NativeError(f"No unique committed record for stage {stage}")
    index, record = matches[0]
    digests = {name: record.get(name + "_sha256") for name in ("stdout", "stderr")}
    size = record.get("log_bytes_retained")
    if (
        type(size) is not int
        or size < 0
        or any(not _matches(digest, r"[0-9a-f]{64}") for digest in digests.values())
    ):
        raise NativeError("Malformed committed stage log record")
    parent = destination / "stage-logs"
    local = parent / stage
    local.mkdir(mode=0o700, parents=True, exist_ok=True)
    _sync_directory(destination)
    _sync_directory(parent)
    remaining = size
    for name, digest in digests.items():
        remaining -= _retain_stream(
            volume,
            f"{remote}/work/{index:03d}-{stage}/{name}.bin",
            local / (name + ".bin"),
            cast(str, digest),
            remaining,
        )
    if remaining != 0:
        raise NativeError("Stage streams differ from the recorded total byte count")
    acquisition = local / "acquisition.json"
    _retain_control(
        acquisition,
        {
            "kind": "MODAL_STAGE_LOG_ACQUISITION_V1",
            "run_id": intent["run_id"],
            "input_digest": intent["input_digest"],
            "sandbox_id": intent["sandbox_id"],
            "volume_id": intent["volume_id"],
            "stage": stage,
            "result_sha256": result_digest,
            "stream_sha256": digests,
            "bytes": size,
        },
    )
    return str(acquisition)


def _collect(destination: Path, intent: dict[str, Any], receipt: dict[str, Any]) -> dict[str, Any]:
    acquisition = {
        "kind": "MODAL_NATIVE_ACQUISITION_V1",
        "run_id": intent["run_id"],
        "input_digest": intent["input_digest"],
        "sandbox_id": intent["sandbox_id"],
        "image_id": intent["options"]["image"],
        "volume_id": intent["volume_id"],
        "receipt_sha256": hashlib.sha256(_json(receipt)).hexdigest(),
        "scope": "ORIGINAL_REMOTE_VALIDATION",
        "vm_cleanup": intent["vm_cleanup"],
    }
    expected = destination.parent / (destination.name + ".expected.json")
    try:
        with expected.open("rb") as stream:
            old_raw = stream.read(_CONTROL_BYTES + 1)
    except FileNotFoundError:
        old_raw = None
    changed = old_raw != _json(acquisition)
    if old_raw is not None and changed:
        old = _acquisition(old_raw)
        if (
            old | {"vm_cleanup": acquisition["vm_cleanup"]} != acquisition
            or old.get("vm_cleanup") != "UNKNOWN"
            or acquisition["vm_cleanup"] != "CONFIRMED"
        ):
            raise NativeError("Retained acquisition identity changed; no automatic replacement")
        _retain_control(expected.with_suffix(".previous.json"), old)
    _retain_control(destination / "receipt.json", receipt)
    if old_raw is None or not changed:
        _retain_control(expected, acquisition)
    else:
        _save(expected, acquisition)
    return inspect(destination, expected_request=expected.read_bytes())


def _acquisition(expected_request: bytes) -> dict[str, Any]:
    acquired = _control(expected_request)
    if (
        type(acquired) is not dict
        or acquired.get("kind") != "MODAL_NATIVE_ACQUISITION_V1"
        or set(acquired)
        != {
            "kind",
            "run_id",
            "input_digest",
            "sandbox_id",
            "image_id",
            "volume_id",
            "receipt_sha256",
            "scope",
            "vm_cleanup",
        }
        or acquired["scope"] != "ORIGINAL_REMOTE_VALIDATION"
    ):
        raise NativeError("Independent Modal acquisition context is unavailable")
    if (
        not _matches(acquired["run_id"], r"[0-9a-f]{32}")
        or not _matches(acquired["input_digest"], r"[0-9a-f]{64}")
        or not _matches(acquired["receipt_sha256"], r"[0-9a-f]{64}")
        or not _matches(acquired["sandbox_id"], r"sb-[a-zA-Z0-9]+")
        or not _matches(acquired["image_id"], r"im-[a-zA-Z0-9]+")
        or not _matches(acquired["volume_id"], r"vo-[a-zA-Z0-9]+")
        or type(acquired["vm_cleanup"]) is not str
        or acquired["vm_cleanup"] not in {"CONFIRMED", "UNKNOWN"}
    ):
        raise NativeError("Malformed independent Modal acquisition context")
    return acquired


def _select_retained_export(
    request: verify.VerificationRequest, options: ModalOptions, acquisition_path: Path
) -> dict[str, Any]:
    digest = verify._export_digest(request)
    if options.create_volume:
        raise verify.RequestError("Retained export reuse requires the original existing Volume")
    acquisition_raw, _ = verify._read_bounded_file(acquisition_path, _CONTROL_BYTES)
    acquired = _acquisition(acquisition_raw)
    if acquired["vm_cleanup"] != "CONFIRMED":
        raise verify.RequestError("Retained export reuse requires confirmed original VM cleanup")
    result_raw, result_digest = verify._read_bounded_file(request.project, _CONTROL_BYTES)
    result = _control(result_raw)
    stages = result.get("stages")
    if (
        result.get("kind") != "NATIVE_VERIFICATION_RESULT_V1"
        or result.get("run_id") != acquired["run_id"]
        or result.get("verification") != "PASS"
        or result.get("cleanup") != "CONFIRMED"
        or type(stages) is not list
    ):
        raise verify.RequestError("Select a verified original source result with confirmed cleanup")
    exports = [row for row in stages if type(row) is dict and row.get("name") == "candidate-export"]
    if len(exports) != 1:
        raise verify.RequestError("One original candidate export is required")
    record = exports[0]
    artifact = record.get("export.ndjson")
    if (
        type(record.get("returncode")) is not int
        or record["returncode"] != 0
        or record.get("complete") is not True
        or record.get("cleanup_confirmed") is not True
        or record.get("input_binding_error") is not None
        or type(artifact) is not dict
        or artifact.get("path") != "candidate-export-export.ndjson"
        or artifact.get("sha256") != digest
        or type(artifact.get("bytes")) is not int
        or not 0 < artifact["bytes"] <= request.allocation.storage_bytes
    ):
        raise verify.RequestError(
            "Retained export identity differs from the selected source result"
        )
    return {"acquisition": acquired, "result_sha256": result_digest, "bytes": artifact["bytes"]}


def _stage_retained_export(
    modal: Any, volume: Any, intent: dict[str, Any], destination: Path
) -> None:
    selected = intent["retained_export"]
    acquired = selected["acquisition"]
    original = "runs/" + acquired["run_id"]
    receipt = _validated_remote(
        {**acquired, "remote_prefix": original},
        volume,
        expected_sha256=acquired["receipt_sha256"],
    )
    native = receipt["native"]
    if (
        receipt["remote_validation"] != "VERIFIED"
        or native["verification"] != "PASS"
        or native["cleanup"] != "CONFIRMED"
        or native["result_sha256"] != selected["result_sha256"]
    ):
        raise NativeError("Retained result differs from the committed original receipt")
    export = original + "/context/result/candidate-export-export.ndjson"
    entries = volume.listdir(export, recursive=False)
    if (
        len(entries) != 1
        or entries[0].path != export
        or entries[0].type != modal.volume.FileEntryType.FILE
        or entries[0].size != selected["bytes"]
    ):
        raise NativeError("Original Volume export metadata differs from the authenticated result")
    fresh = intent["remote_prefix"]
    _require_unused_prefix(modal, volume, fresh)
    intent["state"] = "RETAINED_EXPORT_COPY_ATTEMPTED"
    _save(destination / "intent.json", intent)
    volume.copy_files(
        [export],
        fresh + "/" + verify._modal_staged_export_name(intent["input_digest"]),
    )


def _require_unused_prefix(modal: Any, volume: Any, fresh: str) -> None:
    try:
        volume.listdir(fresh, recursive=False)
    except modal.exception.NotFoundError:
        return
    raise NativeError("Modal submission requires an unused run prefix")


def _paper_coverage(destination: Path, acquired: dict[str, Any]) -> dict[str, Any] | None:
    try:
        with tarfile.open(destination / "input.tar", "r:") as bundle:
            stream = bundle.extractfile("wire.json")
            if stream is None:
                return None
            with stream:
                wire = _control(stream.read(_CONTROL_BYTES + 1))
            # The independently acquired input digest authenticates the
            # selection even when the surrounding local tar is untrusted.
            if (
                wire.pop("input_digest", None) != acquired["input_digest"]
                or hashlib.sha256(_json(wire)).hexdigest() != acquired["input_digest"]
                or wire["run_id"] != acquired["run_id"]
            ):
                return None
            selection = wire["selection"]
            plan = None
            if selection["claims"]:
                name = "claim-inputs/plan.json"
                stream = bundle.extractfile(name)
                if stream is None:
                    return None
                with stream:
                    raw = stream.read(_CONTROL_BYTES + 1)
                if hashlib.sha256(raw).hexdigest() != wire["files"][name]:
                    return None
                plan = _control(raw)
        candidate = wire["candidate_snapshot"]
        coverage = report.paper_coverage(
            selection,
            source_digest=candidate["archive_sha256"] if candidate is not None else None,
            source_files=candidate["files"] if candidate is not None else None,
            claim_plan=plan,
        )
        if "export_sha256" in selection:
            coverage["scope"] = "FROZEN_EXPORT"
        return coverage
    except (KeyError, OSError, ValueError, NativeError, tarfile.TarError):
        # Compact historical custody can omit the bundle and still validate
        # the acquired receipt. Publish only the coverage we can establish.
        return None


def inspect(destination: Path, *, expected_request: bytes) -> dict[str, Any]:
    """Offline receipt validation using separately retained acquisition evidence."""
    acquired = _acquisition(expected_request)
    intent = _local_control(destination / "intent.json")
    options = _intent_options(intent)
    if (
        any(
            acquired[key] != intent[key]
            for key in ("run_id", "input_digest", "sandbox_id", "volume_id")
        )
        or acquired["image_id"] != options.image
        or (acquired["vm_cleanup"] == "CONFIRMED" and intent["vm_cleanup"] != "CONFIRMED")
    ):
        raise NativeError("Acquisition differs from the retained exact Modal intent")
    with (destination / "receipt.json").open("rb") as stream:
        raw = stream.read(_CONTROL_BYTES + 1)
    if hashlib.sha256(raw).hexdigest() != acquired["receipt_sha256"]:
        raise NativeError("Receipt was substituted after authenticated acquisition")
    receipt = _control(raw)
    _validate_receipt(receipt, intent)
    if (
        receipt.get("run_id") != acquired["run_id"]
        or receipt.get("input_digest") != acquired["input_digest"]
    ):
        raise NativeError("Receipt belongs to another selected Modal run")
    native = receipt.get("native")
    if native is not None:
        native = {key: value for key, value in native.items() if key != "assurance_status"}
    focused_result = receipt.get("focused")
    validated = receipt.get("remote_validation") == "VERIFIED"
    observation = focused_result if type(focused_result) is dict else native
    native_exit = observation.get("exit_code") if type(observation) is dict else 3
    complete = validated and acquired["vm_cleanup"] == "CONFIRMED"
    exit_code = 1 if native_exit == 1 else 0 if complete and native_exit == 0 else 3
    summary = {
        "operation": "modal-verify",
        "run_id": acquired["run_id"],
        "destination": str(destination),
        "native": native,
        **({"scope": native["scope"]} if type(native) is dict and "scope" in native else {}),
        **({"scope": focused.SCOPE, "focused": focused_result} if "focused" in receipt else {}),
        "remote_validation": receipt.get("remote_validation"),
        "hosting_status": "COMPLETE" if complete else "INCOMPLETE",
        "vm_cleanup": acquired["vm_cleanup"],
        "sandbox_id": acquired["sandbox_id"],
        "volume_id": acquired["volume_id"],
        "inspection_scope": acquired["scope"],
        "consumer_acceptance": "NOT_ASSERTED",
        "exit_code": exit_code,
        "errors": receipt.get("errors", []),
    }
    summary.update(report.run_report(summary, _paper_coverage(destination, acquired)))
    return summary


def _poll_cleanup(sandbox: Any, intent: dict[str, Any], destination: Path) -> None:
    try:
        code = sandbox.poll()
        intent["vm_returncode"] = code
        intent["last_poll"] = (
            "LIVE" if code is None else "TERMINAL" if type(code) is int else "UNKNOWN"
        )
        if type(code) is int:
            intent["vm_cleanup"] = "CONFIRMED"
    except Exception as error:
        intent["last_poll"] = "UNKNOWN"
        intent["poll_error"] = f"{type(error).__name__}: {error}"
    _save(destination / "intent.json", intent)


def _stop(sandbox: Any, intent: dict[str, Any], destination: Path) -> None:
    with (destination / "stop.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        try:
            _terminate_live(sandbox)
        except Exception as error:
            intent["termination_error"] = f"{type(error).__name__}: {error}"
        _poll_cleanup(sandbox, intent, destination)


def _terminate_live(sandbox: Any) -> None:
    try:
        code = sandbox.poll()
    except Exception:
        code = None
    if type(code) is not int:
        sandbox.terminate(wait=True)


def _owned_sandbox(intent: dict[str, Any], options: ModalOptions) -> Any:
    modal = _sdk()
    sandbox = (
        modal.Sandbox.from_id(intent["sandbox_id"])
        if intent["sandbox_id"]
        else modal.Sandbox.from_name(options.app, intent["name"])
    )
    tags = sandbox.get_tags()
    if (
        (intent["sandbox_id"] is not None and sandbox.object_id != intent["sandbox_id"])
        or tags.get("run") != intent["run_id"]
        or tags.get("input") != intent["input_digest"]
    ):
        raise NativeError("Recovered resource does not belong to this exact frozen request")
    return sandbox


def _interrupt_owned_run(destination: Path) -> dict[str, Any]:
    """Explicit stop while the original broker handler owns the journal lock."""
    with (destination / "stop.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        intent = _local_control(destination / "intent.json")
        options = _intent_options(intent)
        if intent["sandbox_id"] is None:
            raise NativeError(
                "Stop requires the original VM identity. Reconcile the pending create."
            )
        sandbox = _owned_sandbox(intent, options)
        _terminate_live(sandbox)
        terminal = type(sandbox.poll()) is int
        return {
            "operation": "modal-stop",
            "run_id": intent["run_id"],
            "sandbox_id": sandbox.object_id,
            "vm_cleanup": "CONFIRMED" if terminal else "UNKNOWN",
            "exit_code": 0 if terminal else 3,
        }


def _relay_progress(line: str, run_id: str, progress: Callable[[str], None] | None) -> bool:
    if len(line) > 2048 or not line.startswith("{"):
        return False
    try:
        event = json.loads(line)
    except ValueError:
        return False
    if type(event) is not dict or event.get("kind") != "NATIVE_PROGRESS_V1":
        return False
    if event.get("run_id") == run_id and progress is not None:
        try:
            progress(json.dumps(event, sort_keys=True, separators=(",", ":")))
        except (OSError, ValueError):
            pass
    return True


def _usd(value: object, *, settlement: bool = False) -> Decimal:
    try:
        amount = Decimal(str(value))
    except InvalidOperation as error:
        raise verify.RequestError("Use finite nonnegative USD amounts") from error
    exponent = amount.as_tuple().exponent
    if type(exponent) is not int or not 0 <= amount <= 1_000_000:
        raise verify.RequestError("Use finite nonnegative USD amounts up to 1000000")
    if not settlement and exponent < -6:
        raise verify.RequestError("Use USD policy amounts with up to six decimal places")
    return amount


def _accounted_settlement(value: object) -> Decimal:
    # Keep the exact charge in the ledger and never round available budget up.
    amount = _usd(value, settlement=True)
    return amount.quantize(Decimal("0.000001"), rounding=ROUND_CEILING)


def _campaign_quote(
    path: Path, options: ModalOptions
) -> tuple[Decimal, Decimal, Decimal, Path, str]:
    path = path.resolve(strict=True)
    policy = planning.read_object(path)
    fields = {"ceiling_usd", "other_reserved_usd_per_run"}
    ceiling = _usd(policy.get("ceiling_usd"))
    other = _usd(policy.get("other_reserved_usd_per_run"))
    compute = Decimal(
        planning.price(
            {k: v for k, v in policy.items() if k not in fields},
            cpu=options.cpu_limit,
            memory_mib=options.memory_limit_mib,
            milliseconds=options.timeout_seconds * 1000,
        )
    )
    digest = hashlib.sha256(_json(policy)).hexdigest()
    return ceiling, compute, other, path.with_name(path.name + ".ledger.json"), digest


def _campaign_state(ledger: Path, digest: str) -> dict[str, Any]:
    try:
        state = _local_control(ledger)
    except FileNotFoundError:
        return {"policy_sha256": digest, "entries": {}}
    if state.get("policy_sha256") != digest or type(state.get("entries")) is not dict:
        raise verify.RequestError("Use the original campaign policy for this ledger")
    return state


def _campaign_exposure(state: dict[str, Any]) -> Decimal:
    return sum(
        (
            _accounted_settlement(row["settled_usd"])
            if "settled_usd" in row
            else _usd(row["reserved_usd"])
            for row in state["entries"].values()
        ),
        Decimal(0),
    )


def _campaign_reserve(path: Path, intent: dict[str, Any], options: ModalOptions) -> None:
    ceiling, compute, other, ledger, digest = _campaign_quote(path, options)
    with ledger.with_suffix(".lock").open("ab") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        state = _campaign_state(ledger, digest)
        entries = state["entries"]
        identity = intent["run_id"]
        if identity in entries:
            raise verify.RequestError(
                "This run identity is already reserved. Recover its original result."
            )
        exposed = _campaign_exposure(state)
        reserve = compute + other
        if exposed + reserve > ceiling:
            raise verify.RequestError(
                f"Campaign authority exhausted. USD {exposed} committed, "
                f"{reserve} requested, {ceiling} selected."
            )
        entries[identity] = {
            "input_digest": intent["input_digest"],
            "compute_reserved_usd": str(compute),
            "other_reserved_usd": str(other),
            "reserved_usd": str(reserve),
        }
        _save(ledger, state)


def _pre_effect(intent: dict[str, Any]) -> bool:
    return intent["sandbox_id"] is None and (
        (intent["state"] == "PREPARED" and intent["volume_id"] is None)
        or intent["state"] == "VOLUME_LOOKUP"
    )


def _settle_campaign(intent: dict[str, Any], path: Path) -> dict[str, str]:
    pre_effect = _pre_effect(intent)
    if (not pre_effect and intent["vm_cleanup"] != "CONFIRMED") or not intent.get(
        "campaign_budget"
    ):
        raise verify.RequestError(
            "Settlement requires a terminal observation and a recorded campaign"
        )
    settlement = planning.read_object(path, exact_decimals=True)
    if (
        set(settlement) != {"run_id", "sandbox_id", "settled_usd", "billing_reference"}
        or settlement["run_id"] != intent["run_id"]
        or settlement["sandbox_id"] != intent["sandbox_id"]
        or type(settlement["billing_reference"]) is not str
        or not settlement["billing_reference"].strip()
    ):
        raise verify.RequestError(
            "Settlement must identify the exact run, sandbox and billing source"
        )
    amount = _usd(settlement["settled_usd"], settlement=True)
    if pre_effect and amount:
        raise verify.RequestError("A journaled pre-effect reservation can settle only at zero")
    selected = Path(intent["campaign_budget"])
    ledger = selected.with_name(selected.name + ".ledger.json")
    with ledger.with_suffix(".lock").open("ab") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        state = _local_control(ledger)
        entry = state["entries"].get(intent["run_id"])
        if type(entry) is not dict or entry.get("input_digest") != intent["input_digest"]:
            raise verify.RequestError("Settlement differs from the recorded reservation")
        if "settled_usd" in entry:
            if (
                amount != _usd(entry["settled_usd"], settlement=True)
                or entry["billing_reference"] != settlement["billing_reference"]
            ):
                raise verify.RequestError("This reservation already has a different settlement")
        else:
            entry["settled_usd"] = str(amount)
            entry["billing_reference"] = settlement["billing_reference"]
            _save(ledger, state)
        return {
            "status": "SETTLED",
            "settled_usd": entry["settled_usd"],
            "accounted_usd": str(_accounted_settlement(entry["settled_usd"])),
        }


def _dispatch(
    sandbox: Any,
    destination: Path,
    intent: dict[str, Any],
    seconds: int,
    progress: Callable[[str], None] | None,
) -> None:
    intent["dispatch_nonce"] = secrets.token_hex(16)
    intent["state"] = "EXEC_ATTEMPTED_UNKNOWN"
    _save(destination / "intent.json", intent)
    process = sandbox.exec(
        "python", "-I", "-B", "-c", _bootstrap(intent), timeout=seconds, bufsize=1
    )
    intent["state"] = "EXEC_ACKNOWLEDGED"
    _save(destination / "intent.json", intent)
    _relay_progress(
        json.dumps(
            {
                "kind": "NATIVE_PROGRESS_V1",
                "event": "modal-dispatched",
                "run_id": intent["run_id"],
                "sandbox_id": sandbox.object_id,
            }
        ),
        intent["run_id"],
        progress,
    )
    with (destination / "worker.stdout").open("x") as output:
        for line in process.stdout:
            if not _relay_progress(line, intent["run_id"], progress):
                output.write(line)
                output.flush()
    (destination / "worker.stderr").write_text(process.stderr.read())
    intent["worker_returncode"] = process.wait()
    intent["state"] = "WORKER_EXIT_OBSERVED"
    _save(destination / "intent.json", intent)


def _hold_for_repair(parent: dict[str, Any], receipt: dict[str, Any]) -> bool:
    result = receipt.get("focused")
    return bool(
        parent.get("keep_for_repair")
        and receipt["remote_validation"] == "VERIFIED"
        and result is not None
        and result["cleanup"] == "CONFIRMED"
        and result["exit_code"] != 0
    )


def _read_wire(destination: Path, intent: dict[str, Any]) -> dict[str, Any]:
    bundle_path = destination / "input.tar"
    if verify._digest(bundle_path) != intent["bundle_sha256"]:
        raise NativeError("Local prepared bundle changed")
    with tarfile.open(bundle_path, "r:") as bundle:
        stream = bundle.extractfile("wire.json")
        if stream is None:
            raise NativeError("Prepared bundle lacks its input record")
        with stream:
            return _control(stream.read(_CONTROL_BYTES + 1))


def _repair_seconds(parent: dict[str, Any]) -> int:
    started = parent.get("started_monotonic")
    monotonic = time.monotonic()
    if not isinstance(started, (float, int)) or monotonic < started:
        raise NativeError("The original VM lease clock cannot be reconciled")
    return math.floor(
        min(
            float(parent["lease_deadline_unix"]) - time.time(),
            float(parent["options"]["timeout_seconds"]) - (monotonic - started),
        )
    )


def _dispatch_repair(
    destination: Path,
    parent: dict[str, Any],
    location: Path,
    intent: dict[str, Any],
    sandbox: Any,
    progress: Callable[[str], None] | None,
) -> None:
    seconds = _repair_seconds(parent)
    reserve = parent["cleanup_reserve_seconds"]
    if seconds <= reserve:
        raise NativeError("The original lease expired during repair staging")
    intent["dispatch_work_seconds"] = seconds - reserve
    _save(location / "intent.json", intent)
    try:
        _dispatch(sandbox, location, intent, seconds, progress)
    except KeyboardInterrupt:
        _stop(sandbox, parent, destination)
        intent["vm_cleanup"] = parent["vm_cleanup"]
        _save(location / "intent.json", intent)
        raise


def _active_revision(destination: Path, parent: dict[str, Any]) -> tuple[Path, dict[str, Any]]:
    identity = parent.get("active_revision")
    if identity is None:
        return destination, parent
    if not _matches(identity, _ID.pattern):
        raise NativeError("Malformed active revision identity")
    location = destination / "revisions" / identity
    intent = _local_control(location / "intent.json")
    _intent_options(intent)
    if (
        intent["run_id"] != identity
        or intent.get("parent_run_id") != parent["run_id"]
        or intent["sandbox_id"] != parent["sandbox_id"]
        or intent["volume_id"] != parent["volume_id"]
        or intent["options"] != parent["options"]
        or intent.get("focused_checks") != parent.get("focused_checks")
    ):
        raise NativeError("Local repair revision differs from its original VM")
    return location, intent


def _repair(
    destination: Path,
    parent: dict[str, Any],
    predecessor: tuple[Path, dict[str, Any]],
    sandbox: Any,
    volume: Any,
    project: Path,
    *,
    progress: Callable[[str], None] | None,
) -> tuple[Path, dict[str, Any]]:
    if parent["vm_cleanup"] == "CONFIRMED" or parent.get("last_poll") != "LIVE":
        raise NativeError("Same-VM repair requires a confirmed live original lease")
    reserve = parent["cleanup_reserve_seconds"]
    if _repair_seconds(parent) <= reserve:
        raise NativeError("The original lease has no usable repair time")
    previous_path, previous = predecessor
    if previous.get("parent_run_id") and previous["state"] == "PREPARED":
        prepared = _read_wire(previous_path, previous)
        with tempfile.TemporaryDirectory(prefix="odproof-repair-confirm-") as temporary:
            current = source.snapshot_project(
                project,
                Path(temporary) / "candidate.tar",
                configuration=discover(project),
                auxiliary_files=tuple(prepared["selection"]["auxiliary_files"]),
            )
        if current.archive_sha256 != previous["source_sha256"]:
            raise verify.RequestError("Resume the exact prepared repair source")
        _dispatch_repair(destination, parent, previous_path, previous, sandbox, progress)
        return previous_path, previous
    receipt = _validated_remote(previous, volume)
    if not _hold_for_repair(parent, receipt):
        raise NativeError(
            "A repair requires a retained focused failure with confirmed stage cleanup"
        )
    _collect(previous_path, previous, receipt)
    old_wire = _read_wire(previous_path, previous)
    selection = old_wire["selection"]
    if receipt["focused"]["retained_bytes"] >= selection["allocation"]["storage_bytes"]:
        raise NativeError("No selected retained storage remains for the repair")
    identity = secrets.token_hex(16)
    location = destination / "revisions" / identity
    location.parent.mkdir(mode=0o700, exist_ok=True)
    request = verify.VerificationRequest(
        project=project,
        destination=location,
        run_id=identity,
        allocation=Allocation(**selection["allocation"]),
        inspector_bytes=selection["inspector_bytes"],
        environment=Path(selection["environment"]) if selection["environment"] else None,
        auxiliary_files=tuple(selection["auxiliary_files"]),
    )
    intent = prepare(
        request,
        _intent_options(parent),
        repair_checks=selection["focused_checks"],
        keep_for_repair=True,
    )
    new_wire = _read_wire(location, intent)
    old, new = old_wire["candidate_snapshot"], new_wire["candidate_snapshot"]
    before = {row["path"]: row for row in old["files"]}
    after = {row["path"]: row for row in new["files"]}
    if (
        before.keys() != after.keys()
        or old["metadata_sha256"] != new["metadata_sha256"]
        or new_wire["selection"] != selection
        or {k: v for k, v in old_wire["files"].items() if k.startswith("runtime/")}
        != {k: v for k, v in new_wire["files"].items() if k.startswith("runtime/")}
    ):
        raise verify.RequestError(
            "Repair must keep reviewed source membership, locks, selection and runner"
        )
    changed = sorted(path for path in before if before[path] != after[path])
    if not changed or any(
        not path.endswith(".lean") or path in selection["auxiliary_files"] for path in changed
    ):
        raise verify.RequestError(
            "Repair must change only owned Lean sources. Typed scratch files stay frozen."
        )
    intent.update(
        {
            "parent_run_id": parent["run_id"],
            "remote_prefix": parent["remote_prefix"] + "/repair-" + identity,
            "sandbox_id": parent["sandbox_id"],
            "volume_id": parent["volume_id"],
            "work_deadline_unix": parent["work_deadline_unix"],
            "expected_tools": parent.get("expected_tools", {}),
            "repair_context": {
                "environment_input_digest": parent["input_digest"],
                "retained_offset": receipt["focused"]["retained_bytes"],
                "predecessor": {
                    "run_id": previous["run_id"],
                    "input_digest": previous["input_digest"],
                    "source_sha256": previous["source_sha256"],
                    "changed_paths": changed,
                },
            },
        }
    )
    _save(location / "intent.json", intent)
    sandbox.filesystem.copy_from_local(location / "input.tar", _upload_path(intent))
    _sync_directory(location.parent)
    # The parent lock and pointer cover the dispatch-acknowledgement gap. If
    # the reply is lost, later recovery only reads this revision's evidence.
    parent["active_revision"] = identity
    _save(destination / "intent.json", parent)
    _dispatch_repair(destination, parent, location, intent, sandbox, progress)
    return location, intent


def run(
    request: verify.VerificationRequest,
    options: ModalOptions,
    *,
    progress: Callable[[str], None] | None = None,
    retained_export: Path | None = None,
    expected_selection: str | None = None,
    campaign_budget: Path | None = None,
    retry_of: Path | None = None,
    focused_checks: Path | None = None,
    keep_for_repair: bool = False,
    expected_tools: dict[str, str] | None = None,
) -> dict[str, Any]:
    if campaign_budget is None:
        raise verify.RequestError("Select the approved --campaign-budget for this Modal submission")
    if retry_of is not None:
        predecessor = _local_control(retry_of / "intent.json")
        _intent_options(predecessor)
        if predecessor["vm_cleanup"] != "CONFIRMED":
            command = shlex.join(("formal-code", "recover", str(retry_of)))
            raise verify.RequestError(f"Reconcile the predecessor's exact VM first with {command}")
    intent = prepare(
        request,
        options,
        retained_export=retained_export,
        focused_checks=focused_checks,
        keep_for_repair=keep_for_repair,
    )
    destination = request.destination
    if expected_selection is not None and expected_selection != intent["selection_sha256"]:
        raise verify.RequestError("Prepared inputs or allocation differ from the reviewed preview")
    if expected_tools:
        intent["expected_tools"] = expected_tools
        _save(destination / "intent.json", intent)
    _relay_progress(
        _json(
            {
                "kind": "NATIVE_PROGRESS_V1",
                "event": "modal-plan",
                "run_id": intent["run_id"],
                "selection_sha256": intent["selection_sha256"],
            }
        )
        .decode()
        .strip(),
        intent["run_id"],
        progress,
    )
    with (destination / "controller.lock").open("xb") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        sandbox = None
        if retry_of is not None:
            intent["retry_of"] = {
                "run_id": predecessor["run_id"],
                "sandbox_id": predecessor["sandbox_id"],
                "error": predecessor.get("error"),
                "directory": str(retry_of.resolve()),
            }
        budget = campaign_budget.resolve(strict=True)
        intent["campaign_budget"] = str(budget)
        _save(destination / "intent.json", intent)
        _campaign_reserve(budget, intent, options)
        modal = _sdk()
        try:
            intent["state"] = "VOLUME_LOOKUP"
            _save(destination / "intent.json", intent)
            app = modal.App.lookup(options.app, create_if_missing=False)
            retained = intent.get("retained_export")
            selected_id = (
                options.volume.removeprefix("id:") if options.volume.startswith("id:") else None
            )
            if retained is not None:
                original_id = retained["acquisition"]["volume_id"]
                if selected_id is not None and selected_id != original_id:
                    raise NativeError("Selected Volume differs from the original acquisition")
                selected_id = original_id
            volume = (
                modal.Volume.from_id(selected_id)
                if selected_id is not None
                else modal.Volume.from_name(
                    options.volume, create_if_missing=options.create_volume, version=2
                )
            )
            if options.create_volume:
                intent["state"] = "VOLUME_LOOKUP_OR_CREATE_ATTEMPTED"
                _save(destination / "intent.json", intent)
            volume.hydrate()
            if selected_id is not None and (
                volume.object_id != selected_id or volume._is_v1 is not False
            ):
                # SDK 1.6.4 has no public version accessor for ID hydration.
                raise NativeError("Selected identity must point to an existing Volume v2")
            intent["volume_id"] = volume.object_id
            if retained is not None:
                if not options.volume.startswith("id:") and volume.name != options.volume:
                    raise NativeError("Selected Volume differs from the original acquisition")
                _stage_retained_export(modal, volume, intent, destination)
            else:
                _require_unused_prefix(modal, volume, intent["remote_prefix"])
            if options.environment_archive is not None:
                prefix, _, _ = options.environment_archive.partition("@")
                # SDK 1.6.4 permits only one Sandbox mount per Volume. Bind this
                # run's staging name to the frozen input, and leave other prefixes alone.
                staged_name = f"environment-{intent['input_digest']}.tar.zst"
                intent["state"] = "ENVIRONMENT_COPY_ATTEMPTED"
                _save(destination / "intent.json", intent)
                volume.copy_files(
                    [prefix + "/environment.tar.zst"],
                    intent["remote_prefix"] + "/" + staged_name,
                )
            intent["state"] = "CREATE_ATTEMPTED_UNKNOWN"
            intent["started_unix"] = time.time()
            vm_requested = time.monotonic()
            intent["started_monotonic"] = vm_requested
            intent["lease_deadline_unix"] = intent["started_unix"] + options.timeout_seconds
            intent["cleanup_reserve_seconds"] = min(30, options.timeout_seconds // 10)
            intent["work_deadline_unix"] = (
                intent["lease_deadline_unix"] - intent["cleanup_reserve_seconds"]
            )
            _save(destination / "intent.json", intent)
            sandbox = modal.Sandbox.create(
                "sleep",
                str(options.timeout_seconds),
                app=app,
                name=intent["name"],
                tags={
                    "project": "odproof",
                    "run": intent["run_id"],
                    "input": intent["input_digest"],
                },
                image=modal.Image.from_id(options.image),
                runtime="vm",
                timeout=options.timeout_seconds,
                cpu=(options.cpu_request, options.cpu_limit),
                memory=(options.memory_request_mib, options.memory_limit_mib),
                block_network=True,
                include_oidc_identity_token=False,
                volumes={
                    "/evidence": volume.with_mount_options(sub_path="/" + intent["remote_prefix"])
                },
            )
            intent["sandbox_id"] = sandbox.object_id
            intent["state"] = "CREATED"
            _save(destination / "intent.json", intent)
            _relay_progress(
                json.dumps(
                    {
                        "kind": "NATIVE_PROGRESS_V1",
                        "event": "modal-created",
                        "run_id": intent["run_id"],
                        "sandbox_id": sandbox.object_id,
                        "creation_elapsed_ms": int((time.monotonic() - vm_requested) * 1000),
                    }
                ),
                intent["run_id"],
                progress,
            )
            sandbox.filesystem.copy_from_local(destination / "input.tar", _upload_path(intent))
            elapsed = _lease_elapsed(intent["started_unix"], vm_requested)
            exec_seconds = math.floor(options.timeout_seconds - elapsed)
            intent["dispatch_work_seconds"] = exec_seconds - intent["cleanup_reserve_seconds"]
            if intent["dispatch_work_seconds"] <= 0:
                intent["state"] = "WORKER_UNSTARTED"
                _save(destination / "intent.json", intent)
                _stop(sandbox, intent, destination)
                raise NativeError("The original lease has no usable work time after staging")
            _relay_progress(
                _json(
                    {
                        "kind": "NATIVE_PROGRESS_V1",
                        "event": "modal-work-window",
                        "run_id": intent["run_id"],
                        "remaining_seconds": intent["dispatch_work_seconds"],
                    }
                )
                .decode()
                .strip(),
                intent["run_id"],
                progress,
            )
            _dispatch(sandbox, destination, intent, exec_seconds, progress)
        except KeyboardInterrupt as error:
            intent["error"] = "Operator interrupted the controller"
            try:
                _save(destination / "intent.json", intent)
            finally:
                if sandbox is not None:
                    _stop(sandbox, intent, destination)
            raise NativeError(
                f"Modal run interrupted; reconcile the exact run at {destination}/intent.json"
            ) from error
        except Exception as error:
            intent["error"] = f"{type(error).__name__}: {error}"
            _save(destination / "intent.json", intent)
            message = f"Modal run incomplete: {error}. Retain {destination / 'intent.json'}."
            if sandbox is not None or intent["state"] == "CREATE_ATTEMPTED_UNKNOWN":
                command = shlex.join(("formal-code", "recover", str(destination)))
                message += f" Reconcile with {command} before submitting again."
            raise NativeError(message) from error
        receipt = _validated_remote(intent, volume) if keep_for_repair else None
        if receipt is None or not _hold_for_repair(intent, receipt):
            _stop(sandbox, intent, destination)
        if intent["vm_cleanup"] == "CONFIRMED":
            _relay_progress(
                _json(
                    {
                        "kind": "NATIVE_PROGRESS_V1",
                        "event": "modal-terminal",
                        "run_id": intent["run_id"],
                        "elapsed_ms": int(
                            _lease_elapsed(intent["started_unix"], vm_requested) * 1000
                        ),
                    }
                )
                .decode()
                .strip(),
                intent["run_id"],
                progress,
            )
        return _collect(destination, intent, receipt or _validated_remote(intent, volume))


def recover(
    destination: Path,
    *,
    stop: bool = False,
    stage_logs: str | None = None,
    settlement: Path | None = None,
    repair: Path | None = None,
    progress: Callable[[str], None] | None = None,
) -> dict[str, Any]:
    """Reconcile an owned VM and optionally dispatch an explicitly selected repair."""
    if type(stop) is not bool:
        raise NativeError("Explicit Boolean cleanup selection required")
    if repair is not None and (stop or stage_logs is not None or settlement is not None):
        raise verify.RequestError(
            "Select a repair separately from stopping, collecting logs or settlement"
        )
    if stage_logs is not None and not _matches(stage_logs, r"[A-Za-z][A-Za-z0-9_.-]{0,127}"):
        raise NativeError("Select a named native stage for log collection")
    with (destination / "controller.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            if stop and repair is None and stage_logs is None and settlement is None:
                return _interrupt_owned_run(destination)
            raise NativeError("The exact Modal run is still being observed") from None
        # Read after taking the same lock as the original controller, so a
        # concurrent state replacement cannot be overwritten by stale state.
        intent = _local_control(destination / "intent.json")
        options = _intent_options(intent)
        if intent.get("parent_run_id") is not None:
            raise NativeError("Recover revisions through the original result directory")
        if settlement is not None and not stop and stage_logs is None and _pre_effect(intent):
            return {
                "operation": "modal-settlement",
                "run_id": intent["run_id"],
                "sandbox_id": None,
                "campaign_settlement": _settle_campaign(intent, settlement),
                "exit_code": 0,
            }
        if intent["volume_id"] is None or (
            intent["sandbox_id"] is None and intent["state"] != "CREATE_ATTEMPTED_UNKNOWN"
        ):
            raise NativeError("No retained VM creation attempt to reconcile")
        accounting = None
        try:
            sandbox = _owned_sandbox(intent, options)
            intent["sandbox_id"] = sandbox.object_id
            _save(destination / "intent.json", intent)
            if intent["vm_cleanup"] != "CONFIRMED":
                if stop:
                    _stop(sandbox, intent, destination)
                else:
                    _poll_cleanup(sandbox, intent, destination)
            if settlement is not None:
                accounting = _settle_campaign(intent, settlement)
            volume = _sdk().Volume.from_id(intent["volume_id"])
            # Ordinary recovery leaves an unfinished worker running. Explicit
            # --stop is a separate exact-resource cleanup selection.
            location, selected = _active_revision(destination, intent)
            if repair is not None:
                location, selected = _repair(
                    destination,
                    intent,
                    (location, selected),
                    sandbox,
                    volume,
                    repair,
                    progress=progress,
                )
            receipt = _validated_remote(selected, volume)
            if (
                not stop
                and intent["vm_cleanup"] != "CONFIRMED"
                and not _hold_for_repair(intent, receipt)
            ):
                _stop(sandbox, intent, destination)
            if selected is not intent:
                selected["vm_cleanup"] = intent["vm_cleanup"]
                _save(location / "intent.json", selected)
            result = _collect(location, selected, receipt)
            if accounting is not None:
                result["campaign_settlement"] = accounting
            if stage_logs is not None:
                result["stage_log_acquisition"] = _collect_stage_logs(
                    location, selected, volume, receipt, stage_logs
                )
            return result
        except Exception as error:
            intent["recovery_error"] = f"{type(error).__name__}: {error}"
            _save(destination / "intent.json", intent)
            if accounting is not None:
                return {
                    "operation": "modal-settlement",
                    "run_id": intent["run_id"],
                    "sandbox_id": intent["sandbox_id"],
                    "vm_cleanup": intent["vm_cleanup"],
                    "campaign_settlement": accounting,
                    "proof_recovery": "INCOMPLETE",
                    "errors": [intent["recovery_error"]],
                    "exit_code": 3,
                }
            raise NativeError(f"Exact Modal recovery incomplete: {error}") from error
