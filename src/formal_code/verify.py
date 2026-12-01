"""One ordinary source-to-verdict operation for supported reviewed projects.

All candidate/reference Lean processes and bulk export validators run through
``native.run_sandboxed``.  Offline synthetic fixture APIs remain separate.
"""

from __future__ import annotations

import hashlib
import io
import json
import os
import re
import secrets
import stat
import tempfile
from collections.abc import Callable, Iterator
from dataclasses import dataclass, replace
from functools import partial
from pathlib import Path, PurePosixPath
from typing import Any, BinaryIO, cast

from formal_code import claim_closure, claim_json, claim_readback, coverage, evidence, run, source
from formal_code.checkers import (
    CHECKERS,
    NANODA_BINARY_NAME,
    NANODA_SANDBOX_PATH,
    NanodaBinary,
    checker_argv,
    nanoda_config,
)
from formal_code.claim_closure import ValidatedClaimPlan, VerifiedClaimFacts, assess_claims
from formal_code.claim_contracts import names
from formal_code.claim_json import ClaimError
from formal_code.config import (
    Dependency,
    LeanOption,
    Library,
    ProjectConfiguration,
    discover,
    validate_configuration,
)
from formal_code.environment import PreparedEnvironment, prepare_environment, stage_lake_origin
from formal_code.evidence import EvidenceError
from formal_code.native import (
    Allocation,
    CgroupSample,
    Mount,
    NativeError,
    OwnedCgroup,
    ProcessProgress,
    ProcessResult,
    _number,
    _root_read,
    delegated_root,
    inspect_delegated_root,
    run_sandboxed,
)
from formal_code.outcomes import (
    CheckerObservation,
    Cleanup,
    Outcome,
    OutcomeFacts,
    Stage,
    Verdict,
    derive_outcome,
)
from formal_code.source import SourceFile, SourceSnapshot

_LEGACY_REQUEST_KIND = "NATIVE_VERIFICATION_REQUEST_V1"
_BUILD_POLICY_REQUEST_KIND = "NATIVE_VERIFICATION_REQUEST_V2"
_REQUEST_KIND = "NATIVE_VERIFICATION_REQUEST_V3"
_CLAIM_POLICY_REQUEST_KIND = "NATIVE_VERIFICATION_REQUEST_V4"
_CERTIFICATE_POLICY_REQUEST_KIND = "NATIVE_VERIFICATION_REQUEST_V5"
_EXPORT_REQUEST_KIND = "NATIVE_EXPORT_REQUEST_V1"
_DIAGNOSTIC_EXPORT_REQUEST_KIND = "NATIVE_EXPORT_REQUEST_V2"
_FROZEN_EXPORT_NAME = "frozen-export.ndjson"
_CERTIFICATE_INSTANCE_REQUEST_KIND = "NATIVE_VERIFICATION_REQUEST_V6"
_INDEPENDENT_REFERENCE_REQUEST_KIND = "NATIVE_VERIFICATION_REQUEST_V7"
_EXACT_CERTIFICATE_REQUEST_KINDS = (
    _CERTIFICATE_INSTANCE_REQUEST_KIND,
    _INDEPENDENT_REFERENCE_REQUEST_KIND,
)
_STRICT_CLAIM_REQUEST_KINDS = (
    _CLAIM_POLICY_REQUEST_KIND,
    _CERTIFICATE_POLICY_REQUEST_KIND,
    _CERTIFICATE_INSTANCE_REQUEST_KIND,
)
_CURRENT_REQUEST_KINDS = (
    _REQUEST_KIND,
    *_STRICT_CLAIM_REQUEST_KINDS,
    _INDEPENDENT_REFERENCE_REQUEST_KIND,
    _EXPORT_REQUEST_KIND,
    _DIAGNOSTIC_EXPORT_REQUEST_KIND,
)
_PERMITTED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
_LATE_CANCELLATION = "Verification cancelled before result publication"
_TOOL_NAMES = (
    "lean",
    "lake",
    "leanexport",
    "leanchecker",
    "leanchecker-paranoid",
    "lean4lean",
    "nanoda_bin",
    "con-leche",
    "con-ron",
)
_RUNTIME_FILES = {
    "builder_driver": Path("builder_driver.py"),
    "producer_driver": Path("producer_driver.py"),
    "inspector_driver": Path("inspector_driver.py"),
    "coverage_driver": Path("coverage_driver.py"),
    "Inspect.lean": Path("lean/Inspect.lean"),
    "Inventory.lean": Path("lean/Inventory.lean"),
    "NameCodec.lean": Path("lean/NameCodec.lean"),
    "Interfaces.lean": Path("lean/Interfaces.lean"),
    "claim_contracts.json": Path("claim_contracts.json"),
}


class RequestError(ValueError):
    """Malformed, unsupported, or inconsistent independent request selection."""


class ExecutionStopped(RuntimeError):
    """A conclusive rejection or operational problem stops downstream stages."""


@dataclass(frozen=True, slots=True)
class VerificationRequest:
    project: Path
    destination: Path
    allocation: Allocation
    inspector_bytes: int = 32 * 1024**2
    targets: tuple[str, ...] = ()
    protected_definitions: tuple[str, ...] = ()
    axiom_free_controls: tuple[str, ...] = ()
    dependency_protected_definitions: tuple[str, ...] = ()
    reference: Path | None = None
    claims: Path | None = None
    environment: Path | None = None
    auxiliary_files: tuple[str, ...] = ()
    cgroup_root: Path | None = None
    run_id: str | None = None
    nanoda_binary: NanodaBinary | None = None
    export_sha256: str | None = None
    independent_reference_layout: bool = False

    def __post_init__(self) -> None:
        if type(self.independent_reference_layout) is not bool:
            raise RequestError("Independent reference layout selection must be Boolean")
        if self.independent_reference_layout and (
            self.reference is None or self.export_sha256 is not None
        ):
            raise RequestError("Independent reference layout requires two explicit source roles")


@dataclass(frozen=True, slots=True)
class VerificationPreparation:
    request: VerificationRequest
    run_id: str
    configuration: ProjectConfiguration
    snapshot: SourceSnapshot
    reference_configuration: ProjectConfiguration
    reference_snapshot: SourceSnapshot
    targets: tuple[str, ...]
    protected: tuple[str, ...]
    plan: ValidatedClaimPlan | None
    environment: PreparedEnvironment | None
    implementation: dict[str, str]
    implementation_digest: str
    environment_digest: str
    tool_identities_digest: str
    request_kind: str = _REQUEST_KIND


@dataclass(frozen=True, slots=True)
class FrozenExport:
    request: VerificationRequest
    run_id: str
    implementation: dict[str, str]
    export_bytes: int
    request_kind: str = _DIAGNOSTIC_EXPORT_REQUEST_KIND
    legacy_lean_diagnostics: bool = False
    plan = None
    targets: tuple[str, ...] = ()
    protected: tuple[str, ...] = ()

    @property
    def lean_diagnostics(self) -> bool:
        return self.request_kind == _DIAGNOSTIC_EXPORT_REQUEST_KIND or self.legacy_lean_diagnostics


@dataclass(frozen=True, slots=True)
class VerificationResult:
    destination: Path
    outcome: Outcome
    run_id: str
    document: dict[str, object]
    claim_assessment: bytes | None = None
    request_document: dict[str, object] | None = None
    claim_plan: ValidatedClaimPlan | None = None

    def checker_outcomes(self) -> list[dict[str, object]]:
        request_kind = cast(str, (self.request_document or {})["kind"])
        outcomes: list[dict[str, object]] = []
        for row in cast(list[dict[str, Any]], self.document["stages"]):
            if row["name"].startswith("checker-"):
                name = row["name"].removeprefix("checker-")
                observed = _process_from_record(row)
                outcomes.append(
                    {
                        "name": name,
                        "returncode": observed.returncode,
                        "complete": observed.complete,
                        "cleanup_confirmed": observed.cleanup_confirmed,
                        "stage": _checker_record_stage(request_kind, row).value,
                    }
                )
        return outcomes

    @property
    def exit_code(self) -> int:
        if self.outcome.overall.value == "PASS":
            if self.claim_assessment is None:
                return 0
            disposition = cast(
                dict[str, object],
                cast(dict[str, object], claim_json.loads(self.claim_assessment))["claim_assurance"],
            )["disposition"]
            if disposition == "MET":
                return 0
            if disposition == "NOT_MET":
                return 1
        # A current adverse claim remains exit 1 even when custody/cleanup is incomplete.
        if self.claim_assessment is not None:
            disposition = cast(
                dict[str, object],
                cast(dict[str, object], claim_json.loads(self.claim_assessment))["claim_assurance"],
            )["disposition"]
            if disposition == "NOT_MET":
                return 1
        return 1 if self.outcome.overall.value == "FAIL" else 3


def _digest(path: Path) -> str:
    value = hashlib.sha256()
    try:
        with path.open("rb") as stream:
            while chunk := stream.read(4 * 1024**2):
                value.update(chunk)
    except OSError as error:
        raise RequestError(f"Cannot hash selected input: {path}") from error
    return value.hexdigest()


def _package_root() -> Path:
    return Path(__file__).resolve().parent


def implementation_identities(*, nanoda_sha256: str | None = None) -> dict[str, str]:
    root = _package_root()
    result: dict[str, str] = {}
    for name in sorted(_TOOL_NAMES):
        result["tool:" + name] = (
            nanoda_sha256
            if name == "nanoda_bin" and nanoda_sha256 is not None
            else _digest(Path("/opt/lean/bin") / name)
        )
    for name, relative in sorted(_RUNTIME_FILES.items()):
        result["helper:" + name] = _digest(root / relative)
    # Every Python implementation file can affect service behavior, not only
    # the three worker entrypoints.  Frozen reference inputs are not runtime code.
    for path in sorted(root.glob("*.py")):
        result["implementation:" + path.name] = _digest(path)
    result["sandbox:bwrap"] = _digest(Path("/usr/bin/bwrap"))
    return result


def _names(values: tuple[str, ...], label: str) -> tuple[str, ...]:
    if type(values) is not tuple or len(set(values)) != len(values):
        raise RequestError(f"Duplicate or non-immutable {label}")
    for value in values:
        if type(value) is not str or not value or len(value) > 4096:
            raise RequestError(f"Invalid {label}")
        try:
            claim_json._check_string(value)
        except ClaimError as error:
            raise RequestError(f"Invalid {label}: {error}") from error
    return values


def _read_bounded_file(path: Path, max_bytes: int) -> tuple[bytes, str]:
    with io.BytesIO() as buffer:
        _, digest, _, _ = evidence._read_artifact(
            path, observation=False, destination=buffer, max_size=max_bytes
        )
        return buffer.getvalue(), digest


def _read_plan(path: Path, *, strict_claim_inputs: bool = True) -> ValidatedClaimPlan:
    try:
        raw, _ = _read_bounded_file(path, claim_json.DEFAULT_MAX_BYTES)
        return claim_closure.validate_claim_plan(
            claim_json.loads(raw), strict_claim_inputs=strict_claim_inputs
        )
    except (EvidenceError, ClaimError) as error:
        raise RequestError(f"Cannot load independently selected claim plan: {error}") from error


def _separate_paths(request: VerificationRequest) -> None:
    project = source._absolute(request.project)
    destination = source._absolute(request.destination)
    if os.path.commonpath((project, destination)) == str(project):
        raise RequestError("Verification destination must be outside the candidate project")
    if request.reference is not None:
        reference = source._absolute(request.reference)
        if os.path.commonpath((reference, destination)) == str(reference):
            raise RequestError("Verification destination must be outside the reference")
        if os.path.commonpath((project, reference)) in {str(project), str(reference)}:
            raise RequestError("Candidate and reference must be separate project roots")


def prepare_verification(request: VerificationRequest) -> VerificationPreparation:
    """Freeze independent source/reference/plan/environment data without executing Lean."""
    if isinstance(request, VerificationRequest) and request.export_sha256 is not None:
        raise RequestError("Frozen exports enter through the ordinary verification operation")
    if type(request) is not VerificationRequest or type(request.allocation) is not Allocation:
        raise RequestError("A complete immutable verification request is required")
    if type(request.inspector_bytes) is not int or not 1 <= request.inspector_bytes <= 1024**3:
        raise RequestError("Inspector output capacity must be between 1 byte and 1 GiB")
    if request.inspector_bytes > request.allocation.storage_bytes:
        raise RequestError("Inspector output cannot exceed retained-storage allocation")
    _separate_paths(request)
    configuration = discover(request.project)
    reference_path = request.reference if request.reference is not None else request.project
    reference_configuration = discover(reference_path)
    if request.environment is not None and not configuration.dependencies:
        raise RequestError("A dependency environment was supplied for a dependency-free project")
    if configuration.dependencies and request.environment is None:
        raise RequestError("A prepared frozen dependency environment is required")
    if configuration.dependencies != reference_configuration.dependencies:
        raise RequestError("Candidate and reference dependency pins differ")
    if (
        not request.independent_reference_layout
        and configuration.libraries != reference_configuration.libraries
    ):
        raise RequestError("Candidate and reference selected module roots differ")
    if configuration.options != reference_configuration.options:
        raise RequestError("Candidate and reference typed Lean options differ")
    if configuration.toolchain != reference_configuration.toolchain:
        raise RequestError("Candidate and reference toolchains differ")
    selected_environment = (
        prepare_environment(request.environment, configuration.dependencies)
        if request.environment is not None
        else None
    )
    run_id = secrets.token_hex(16) if request.run_id is None else request.run_id
    if (
        type(run_id) is not str
        or len(run_id) != 32
        or any(c not in "0123456789abcdef" for c in run_id)
    ):
        raise RequestError("Run identity must be exactly 128 random/selected bits in hexadecimal")
    plan = _read_plan(request.claims) if request.claims is not None else None
    targets = _names(request.targets, "target declarations")
    protected = _names(request.protected_definitions, "protected definitions")
    dependency_protected = _names(
        request.dependency_protected_definitions, "dependency-protected definitions"
    )
    _names(request.axiom_free_controls, "axiom-free controls")
    if plan is not None:
        selected = plan.to_dict()
        if request.reference is None:
            raise RequestError(
                "Claim Closure requires an independently selected comparison reference"
            )
        if targets and set(targets) != set(selected["targets"]):
            raise RequestError("Explicit target selection differs from the claim plan")
        if protected and set(protected) != set(selected["protected_definitions"]):
            raise RequestError("Explicit protected definitions differ from the claim plan")
        if dependency_protected and set(dependency_protected) != set(
            selected["dependency_protected_definitions"]
        ):
            raise RequestError("Explicit dependency protection differs from the claim plan")
        targets = tuple(selected["targets"])
        protected = tuple(selected["protected_definitions"])
        dependency_protected = tuple(selected["dependency_protected_definitions"])
    if request.reference is not None and not targets and not protected:
        raise RequestError("Comparison requires at least one theorem or protected definition")
    _names(dependency_protected, "dependency-protected definitions")
    nanoda = request.nanoda_binary
    nanoda_bytes = nanoda.read() if nanoda is not None else None
    destination = request.destination
    destination.mkdir(parents=False, exist_ok=False, mode=0o700)
    snapshot = source.snapshot_project(
        request.project,
        destination / "candidate-source.tar",
        configuration=configuration,
        auxiliary_files=request.auxiliary_files,
    )
    reference_snapshot = (
        source.snapshot_project(
            reference_path,
            destination / "reference-source.tar",
            configuration=reference_configuration,
            auxiliary_files=request.auxiliary_files,
        )
        if request.reference is not None
        else snapshot
    )
    if nanoda_bytes is not None:
        staged_nanoda = destination / NANODA_BINARY_NAME
        _write(staged_nanoda, nanoda_bytes)
        staged_nanoda.chmod(0o500)
    identities = implementation_identities(nanoda_sha256=nanoda.sha256 if nanoda else None)
    tool_environment = {
        "toolchain": configuration.toolchain,
        "architecture": "x86_64-unknown-linux-gnu",
        "lean_commit": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
        "prepared_environment": selected_environment.digest if selected_environment else None,
    }
    environment_digest = claim_json.digest(tool_environment)
    tool_identities_digest = claim_json.digest(identities)
    implementation_digest = claim_json.digest(
        {
            key: value
            for key, value in identities.items()
            if key.startswith(("implementation:", "helper:"))
        }
    )
    if plan is not None:
        bindings = plan.to_dict()["bindings"]
        options = {option.name: option.value for option in configuration.options}
        expected = {
            "source_bundle_digest": snapshot.archive_sha256,
            "reference_bundle_digest": reference_snapshot.archive_sha256,
            "lean_options_digest": claim_json.digest(options),
            "environment_digest": environment_digest,
            "tool_identities_digest": tool_identities_digest,
            "checker_suite": "PARANOID_ALL",
        }
        if bindings != expected:
            raise RequestError("Claim plan bindings differ from the independently selected context")
        resources = plan.to_dict()["resources"]
        if (
            type(request.allocation.wall_seconds) not in (int, float)
            or request.allocation.wall_seconds > resources["sandbox_seconds"]
            or request.allocation.wall_seconds > resources["work_seconds"]
        ):
            raise RequestError(
                "Selected native allocation exceeds the reviewed claim resource plan"
            )
    request_kind = _REQUEST_KIND
    if plan is not None:
        request_kind = _CLAIM_POLICY_REQUEST_KIND
        if any(claim["certificate"] is not None for claim in plan.to_dict()["claims"]):
            request_kind = _CERTIFICATE_INSTANCE_REQUEST_KIND
    if request.independent_reference_layout:
        request_kind = _INDEPENDENT_REFERENCE_REQUEST_KIND
        request = replace(request, dependency_protected_definitions=dependency_protected)
    prepared = VerificationPreparation(
        request,
        run_id,
        configuration,
        snapshot,
        reference_configuration,
        reference_snapshot,
        targets,
        protected,
        plan,
        selected_environment,
        identities,
        implementation_digest,
        environment_digest,
        tool_identities_digest,
        request_kind=request_kind,
    )
    if plan is not None:
        _stage_reviewed_claims(prepared)
    return prepared


def _modal_staged_export_name(input_digest: str) -> str:
    return f"{input_digest}-{_FROZEN_EXPORT_NAME}"


def _export_digest(request: VerificationRequest) -> str:
    digest = request.export_sha256
    if type(digest) is not str or re.fullmatch("[0-9a-f]{64}", digest) is None:
        raise RequestError("Select a frozen export by exact lowercase SHA-256")
    if any(
        (
            request.reference,
            request.claims,
            request.environment,
            request.targets,
            request.protected_definitions,
            request.axiom_free_controls,
            request.dependency_protected_definitions,
            request.auxiliary_files,
        )
    ):
        raise RequestError("Source, reference and claim selections require a source project")
    if type(request.inspector_bytes) is not int or not (
        1 <= request.inspector_bytes <= min(1024**3, request.allocation.storage_bytes)
    ):
        raise RequestError("Unsupported inspector capacity for the selected storage allowance")
    return digest


def _selected_export(request: VerificationRequest) -> tuple[Path, int, str]:
    digest = _export_digest(request)
    export = source._absolute(request.project)
    size = export.stat(follow_symlinks=False).st_size
    if not 0 < size <= request.allocation.storage_bytes:
        raise RequestError(
            "Frozen export is empty or exceeds the selected retained-storage allowance"
        )
    return export, size, digest


def _prepare_frozen_export(
    request: VerificationRequest, *, expected_bytes: int | None = None
) -> FrozenExport:
    export, size, digest = _selected_export(request)
    if expected_bytes is not None and size != expected_bytes:
        raise NativeError("Frozen export size differs from the controller selection")
    run_id = secrets.token_hex(16) if request.run_id is None else request.run_id
    if type(run_id) is not str or re.fullmatch("[0-9a-f]{32}", run_id) is None:
        raise RequestError("Run identity must be 128 bits in lowercase hexadecimal")
    destination = source._absolute(request.destination)
    nanoda = request.nanoda_binary
    nanoda_bytes = nanoda.read() if nanoda is not None else None
    identities = implementation_identities(nanoda_sha256=nanoda.sha256 if nanoda else None)
    destination.mkdir(mode=0o700, exist_ok=False)
    retained_export = destination / _FROZEN_EXPORT_NAME
    _stream_copy_verified(export, retained_export, expected=(size, digest))
    retained_export.chmod(0o400)
    if nanoda_bytes is not None:
        staged = destination / NANODA_BINARY_NAME
        _write(staged, nanoda_bytes)
        staged.chmod(0o500)
    return FrozenExport(replace(request, destination=destination), run_id, identities, size)


def _json_bytes(value: object) -> bytes:
    return (
        json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"
    ).encode()


def _write(path: Path, raw: bytes) -> None:
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())


def _sha(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _stream_copy_verified(
    source_path: Path, destination_path: Path, *, expected: tuple[int, str]
) -> None:
    """Retain a bounded copy of the artifact previously recorded by the producer."""
    stream = destination_path.open("xb")
    try:
        with stream:
            count, digest, _, _ = evidence._read_artifact(
                source_path, observation=False, destination=stream, expected_size=expected[0]
            )
            if (count, digest) != expected:
                raise NativeError("Source artifact differs from the recorded producer identity")
            stream.flush()
            os.fsync(stream.fileno())
        count, digest, _, _ = evidence._read_artifact(
            destination_path, observation=False, expected_size=expected[0]
        )
        if (count, digest) != expected:
            raise NativeError(f"Streamed copy identity mismatch for {destination_path.name}")
    except (EvidenceError, NativeError, OSError):
        destination_path.unlink(missing_ok=True)
        raise


def _inspector_evidence_present(record: dict[str, object]) -> bool:
    return (
        record.get("name")
        not in (
            "export-inventory",
            "reference-export-inventory",
            "strict-axiom-audit",
            "comparison",
        )
        or "inspect.json" in record
    )


def _monitoring_complete(records: list[dict[str, object]], *, request_kind: str) -> bool:
    """Missing/failed monitoring of any executed role prevents completion."""
    return bool(records) and all(
        record.get("complete") is True
        and record.get("input_binding_error") is None
        and record.get("resource_error") is None
        and record.get("timed_out") is False
        and record.get("output_limit_exceeded") is False
        and "resources" in record
        and (
            request_kind not in _CURRENT_REQUEST_KINDS
            or (
                _inspector_evidence_present(record)
                and (
                    record["name"] not in ("upstream-check", "upstream-comparator")
                    or _baseline_complete(_process_from_record(record))
                )
            )
        )
        for record in records
    )


def _result_stage(result: ProcessResult, *, rejected_code: int | None = 1) -> Stage:
    if result.timed_out:
        return Stage.TIMED_OUT
    if result.resource_error is not None:
        return Stage.OUT_OF_MEMORY if "MEMORY" in result.resource_error else Stage.UNKNOWN_FAILURE
    if result.output_limit_exceeded:
        return Stage.INCOMPLETE
    if result.returncode is None or result.returncode < 0 or not result.complete:
        return Stage.UNKNOWN_FAILURE
    if result.returncode != 0:
        return Stage.REJECTED if result.returncode == rejected_code else Stage.UNKNOWN_FAILURE
    if not result.cleanup_confirmed or result.resource_sample is None:
        return Stage.INCOMPLETE
    return Stage.PASS


def _checker_stage(request_kind: str, name: str, result: ProcessResult) -> Stage:
    """Use the verdict policy bound to the independently held request."""
    if request_kind in (_LEGACY_REQUEST_KIND, _BUILD_POLICY_REQUEST_KIND):
        return _result_stage(result)
    if request_kind not in _CURRENT_REQUEST_KINDS:
        raise NativeError("Unexpected checker outcome policy")
    stage = _result_stage(result, rejected_code=1 if name == "con-ron" else None)
    if stage in (Stage.PASS, Stage.REJECTED) and not _stage_can_continue(result):
        return Stage.INCOMPLETE
    return stage


def _checker_record_stage(request_kind: str, record: dict[str, object]) -> Stage:
    if request_kind in _CURRENT_REQUEST_KINDS and record.get("input_binding_error") is not None:
        return Stage.INCOMPLETE
    name = cast(str, record["name"]).removeprefix("checker-")
    return _checker_stage(request_kind, name, _process_from_record(record))


def _stage_can_continue(result: ProcessResult) -> bool:
    # A known isolated limit event permits a later stage after a fully
    # observed exit and cleanup. A monitor, log or cleanup fault does not.
    return (
        result.complete
        and result.returncode is not None
        and result.cleanup_confirmed
        and result.resource_sample is not None
        and not result.log_truncated
        and not result.output_limit_exceeded
        and result.resource_error in (None, "CGROUP_MEMORY_LIMIT", "CGROUP_PROCESS_LIMIT")
    )


def _baseline_complete(result: ProcessResult) -> bool:
    # The auxiliary exit is diagnostic, but its execution and custody must be observed.
    return not result.timed_out and result.resource_error is None and _stage_can_continue(result)


def _candidate_build_stage(prepared: VerificationPreparation, result: ProcessResult) -> Stage:
    # Lake/Lean build exits are not typed proof rejections. Former requests
    # retain their original verdict semantics when replayed.
    rejected_code = 1 if prepared.request_kind == _LEGACY_REQUEST_KIND else None
    return _result_stage(result, rejected_code=rejected_code)


def _comparison_stage(result: ProcessResult) -> Stage:
    """Classify the lossless protected comparison, retaining operational gaps.

    The trusted producer emits binder-preserving observations before ordinary
    exporter interning. The judge binds those observations to both checked
    exports. Genuine Modal positive and original implicit-binder controls are
    retained in dev/modal-delivery-20261117; JSON flags confer no authority.
    """
    stage = _result_stage(result)
    if result.complete and result.returncode == 2 and stage is Stage.UNKNOWN_FAILURE:
        return Stage.INCOMPLETE
    return stage


def _configuration_document(configuration: ProjectConfiguration) -> dict[str, object]:
    return {
        "name": configuration.name,
        "toolchain": configuration.toolchain,
        "libraries": [
            {"name": library.name, "source_dir": library.source_dir, "roots": list(library.roots)}
            for library in configuration.libraries
        ],
        "options": [
            {"name": option.name, "kind": option.kind, "value": option.value}
            for option in configuration.options
        ],
        "dependencies": [
            {
                "name": dependency.name,
                "url": dependency.url,
                "revision": dependency.revision,
                "input_revision": dependency.input_revision,
                "inherited": dependency.inherited,
                **({"scope": dependency.scope} if dependency.scope else {}),
                **(
                    {"config_file": dependency.config_file}
                    if dependency.config_file != "lakefile"
                    else {}
                ),
            }
            for dependency in configuration.dependencies
        ],
        "metadata": {
            "lakefile.toml": configuration.lakefile.decode("utf-8"),
            "lean-toolchain": configuration.toolchain_file.decode("utf-8"),
            "lake-manifest.json": (
                configuration.manifest.decode("utf-8")
                if configuration.manifest is not None
                else None
            ),
        },
    }


def _configuration_from_document(value: object) -> ProjectConfiguration:
    if type(value) is not dict:
        raise NativeError("Invalid retained project configuration")
    row = cast(dict[str, object], value)
    try:
        metadata = cast(dict[str, object], row["metadata"])
        manifest = metadata["lake-manifest.json"]
        configuration = ProjectConfiguration(
            cast(str, row["name"]),
            cast(str, row["toolchain"]),
            tuple(
                Library(
                    cast(str, library["name"]),
                    cast(str, library["source_dir"]),
                    tuple(cast(list[str], library["roots"])),
                )
                for library in cast(list[dict[str, object]], row["libraries"])
            ),
            tuple(
                LeanOption(
                    cast(str, option["name"]),
                    option["kind"],  # type: ignore[arg-type]
                    option["value"],  # type: ignore[arg-type]
                )
                for option in cast(list[dict[str, object]], row["options"])
            ),
            tuple(
                Dependency(
                    cast(str, dependency["name"]),
                    cast(str, dependency["url"]),
                    cast(str, dependency["revision"]),
                    cast(str | None, dependency["input_revision"]),
                    cast(bool, dependency["inherited"]),
                    cast(str, dependency.get("scope", "")),
                    cast(str, dependency.get("config_file", "lakefile")),
                )
                for dependency in cast(list[dict[str, object]], row["dependencies"])
            ),
            cast(str, metadata["lakefile.toml"]).encode("utf-8"),
            cast(str, metadata["lean-toolchain"]).encode("utf-8"),
            cast(str, manifest).encode("utf-8") if manifest is not None else None,
        )
        validate_configuration(configuration)
        return configuration
    except (KeyError, TypeError, ValueError, UnicodeError) as error:
        raise NativeError("Malformed retained project configuration") from error


def _owned_modules(
    configuration: ProjectConfiguration, snapshot: SourceSnapshot
) -> tuple[str, ...]:
    """All frozen owned modules, including unimported namespace descendants."""
    modules: dict[str, str] = {}
    for row in snapshot.files:
        path = PurePosixPath(row.path)
        if path.suffix != ".lean":
            continue
        for library in configuration.libraries:
            if not path.is_relative_to(library.source_dir):
                continue
            parts = path.relative_to(library.source_dir).with_suffix("").parts
            module = ".".join(parts)
            if not any(module == root or module.startswith(root + ".") for root in library.roots):
                continue
            if not all(part.isidentifier() for part in parts):
                raise RequestError(f"Unsupported owned module path: {row.path}")
            if module in modules and modules[module] != row.path:
                raise RequestError(f"Ambiguous owned module: {module}")
            modules[module] = row.path
    return tuple(sorted(modules))


def _allocation_document(request: VerificationRequest) -> dict[str, object]:
    allocation = request.allocation
    return {
        "memory_bytes": allocation.memory_bytes,
        "supervisor_reserve_bytes": allocation.supervisor_reserve_bytes,
        "processes": allocation.processes,
        "cpu_quota_us": allocation.cpu_quota_us,
        "cpu_period_us": allocation.cpu_period_us,
        "wall_seconds": allocation.wall_seconds,
        "log_bytes": allocation.log_bytes,
        "storage_bytes": allocation.storage_bytes,
        "inspector_bytes": request.inspector_bytes,
    }


def _request_document(prepared: VerificationPreparation | FrozenExport) -> dict[str, object]:
    request = prepared.request
    if isinstance(prepared, FrozenExport):
        return {
            "kind": prepared.request_kind,
            "run_id": prepared.run_id,
            "export_sha256": request.export_sha256,
            "export_bytes": prepared.export_bytes,
            "implementation": prepared.implementation,
            "checker_commands": {
                name: list(
                    checker_argv(
                        name,
                        selected_nanoda=request.nanoda_binary is not None,
                        lean_diagnostics=prepared.lean_diagnostics,
                    )
                )
                for name in CHECKERS
            },
            "nanoda_config_sha256": _sha(nanoda_config()),
            **(
                {"nanoda_binary_sha256": request.nanoda_binary.sha256}
                if request.nanoda_binary is not None
                else {}
            ),
            "allocation": _allocation_document(request),
        }
    return {
        "kind": prepared.request_kind,
        "run_id": prepared.run_id,
        "candidate_configuration": _configuration_document(prepared.configuration),
        "reference_configuration": _configuration_document(prepared.reference_configuration),
        "source_archive_sha256": prepared.snapshot.archive_sha256,
        "source_manifest": [
            {"path": row.path, "size": row.size, "sha256": row.sha256, "mode": row.mode}
            for row in prepared.snapshot.files
        ],
        "metadata_sha256": list(prepared.snapshot.metadata_sha256),
        "reference_manifest": [
            {"path": row.path, "size": row.size, "sha256": row.sha256, "mode": row.mode}
            for row in prepared.reference_snapshot.files
        ],
        "reference_metadata_sha256": list(prepared.reference_snapshot.metadata_sha256),
        "reference_archive_sha256": prepared.reference_snapshot.archive_sha256,
        "comparison_requested": request.reference is not None,
        "targets": list(prepared.targets),
        "protected_definitions": list(prepared.protected),
        "dependency_protected_definitions": list(request.dependency_protected_definitions),
        "axiom_free_controls": list(request.axiom_free_controls),
        "typed_options": [
            {"name": option.name, "kind": option.kind, "value": option.value}
            for option in prepared.configuration.options
        ],
        "root_modules": list(_owned_modules(prepared.configuration, prepared.snapshot)),
        **(
            {
                "reference_root_modules": list(
                    _owned_modules(prepared.reference_configuration, prepared.reference_snapshot)
                )
            }
            if request.independent_reference_layout
            else {}
        ),
        "implementation": prepared.implementation,
        "implementation_digest": prepared.implementation_digest,
        "environment_digest": prepared.environment_digest,
        "tool_identities_digest": prepared.tool_identities_digest,
        "checker_commands": {
            name: list(checker_argv(name, selected_nanoda=request.nanoda_binary is not None))
            for name in CHECKERS
        },
        **(
            {"nanoda_binary_sha256": request.nanoda_binary.sha256}
            if request.nanoda_binary is not None
            else {}
        ),
        "nanoda_config_sha256": _sha(nanoda_config()),
        "claim_plan_sha256": _sha(prepared.plan.canonical_bytes) if prepared.plan else None,
        "allocation": _allocation_document(request),
    }


class _Execution:
    def __init__(
        self,
        prepared: VerificationPreparation | FrozenExport,
        checkpoint: Callable[[], None] | None = None,
        *,
        progress: Callable[[str], None] | None = None,
        cancel_requested: Callable[[], bool] | None = None,
        work_time_remaining: Callable[[], float] | None = None,
        retained_offset: int = 0,
    ):
        self.prepared = prepared
        self.request = prepared.request
        self.root = delegated_root(prepared.request.cgroup_root)
        self.records: list[dict[str, object]] = []
        self.counter = 0
        self.inspector = prepared.request.inspector_bytes
        self.used_storage = 0
        self.last_artifact: object = None
        self.claim_storage_limit = (
            prepared.plan.to_dict()["limits"]["retained_bytes"] if prepared.plan else None
        )
        self.stage_directories: dict[str, Path] = {}
        self.checkpoint = checkpoint
        self.progress = progress
        self.cancel_requested = cancel_requested
        self.work_time_remaining = work_time_remaining
        self.retained_offset = retained_offset

    def _account(self, path: Path) -> None:
        """Charge actual retained regular files once, never predicted decoded RAM."""
        total = self.retained_offset
        for directory, _, files in os.walk(self.request.destination):
            for name in files:
                value = (Path(directory) / name).lstat()
                if not stat.S_ISREG(value.st_mode):
                    raise NativeError("Unexpected non-regular retained result file")
                total += value.st_size
        self.used_storage = total
        if total > self.request.allocation.storage_bytes:
            raise NativeError("Selected retained-storage allowance exhausted")
        if self.claim_storage_limit is not None and total > self.claim_storage_limit:
            raise NativeError("Reviewed claim retained-byte allowance exhausted")

    def _fresh_group(self) -> OwnedCgroup:
        allocation = self.request.allocation
        if self.work_time_remaining is not None:
            available = self.work_time_remaining()
            if available <= 0:
                raise ExecutionStopped("Original work deadline reached before dispatch")
            allocation = replace(allocation, wall_seconds=min(allocation.wall_seconds, available))
        stage_identity = hashlib.sha256(
            f"{self.prepared.run_id}:stage:{self.counter}".encode()
        ).hexdigest()[:32]
        self.counter += 1
        group = OwnedCgroup.create(self.root, stage_identity, allocation)
        group.configure()
        return group

    def _emit_progress(self, stage: str, **metrics: object) -> None:
        if self.progress is None:
            return
        limit = self.request.allocation.storage_bytes
        if self.claim_storage_limit is not None:
            limit = min(limit, self.claim_storage_limit)
        event: dict[str, object] = {
            "kind": "NATIVE_PROGRESS_V1",
            "run_id": self.prepared.run_id,
            "stage": stage,
            "memory_limit_bytes": self.request.allocation.memory_bytes,
            "last_artifact": self.last_artifact,
            "retained_bytes": self.used_storage,
            "retained_limit_bytes": limit,
            **metrics,
        }
        for key, root, control in (
            ("domain_memory_bytes", self.root, "memory.current"),
            ("domain_tasks", self.root, "pids.current"),
            ("supervisor_tasks", self.root / "supervisor", "pids.current"),
        ):
            try:
                event[key] = _number(_root_read(root, control))
            except (NativeError, OSError, source.SnapshotError):
                event[key] = None
        try:
            self.progress(_json_bytes(event).decode("utf-8").rstrip("\n"))
        except (OSError, ValueError):
            # Disconnected diagnostic output has no effect on execution or evidence.
            self.progress = None

    def _progress(self, stage: str, tick: ProcessProgress) -> None:
        sample = tick.sample
        self._emit_progress(
            stage,
            pid=tick.pid,
            elapsed_ms=tick.elapsed_ms,
            log_bytes=tick.log_bytes,
            cpu_ms=sample.cpu_ms if sample is not None else None,
            memory_bytes=sample.memory_current_bytes if sample is not None else None,
            memory_peak_bytes=sample.memory_peak_bytes if sample is not None else None,
            tasks=sample.tasks if sample is not None else None,
        )

    def stage(
        self,
        name: str,
        command: tuple[str, ...],
        *,
        mounts: tuple[Mount, ...],
        environment: dict[str, str] | None = None,
        outputs: tuple[str, ...] = (),
        expected_export_sha256: str | None = None,
        build_role: str | None = None,
    ) -> ProcessResult:
        before = len(self.records)
        observed = None
        failure = None
        try:
            observed = self._stage(
                name,
                command,
                mounts=mounts,
                environment=environment,
                outputs=outputs,
                expected_export_sha256=expected_export_sha256,
                build_role=build_role,
            )
            return observed
        except (ExecutionStopped, NativeError, EvidenceError, OSError, ValueError) as error:
            failure = str(error)
            raise
        finally:
            if self.progress is not None:
                record = self.records[-1] if len(self.records) > before else {}
                self._stage_finished(name, record, observed, failure)

    def _stage_finished(
        self,
        name: str,
        record: dict[str, object],
        observed: ProcessResult | None,
        failure: str | None,
    ) -> None:
        if observed is not None and observed.cleanup_confirmed:
            self.last_artifact = next(
                (
                    item["path"]
                    for item in reversed(record.values())
                    if isinstance(item, dict) and "path" in item and "sha256" in item
                ),
                self.last_artifact,
            )
        resources = record.get("resources")
        sample = resources if isinstance(resources, dict) else {}
        inspection = record.get("inspect.json")
        reason = record.get("resource_error") or failure
        if record.get("timed_out"):
            reason = "Stage wall deadline reached"
        elif record.get("output_limit_exceeded"):
            reason = "Stage log allowance exhausted"
        self._emit_progress(
            name,
            event="stage-finished",
            elapsed_ms=observed.elapsed_ms if observed is not None else None,
            log_bytes=record.get("log_bytes_retained"),
            cpu_ms=sample.get("cpu_ms"),
            memory_bytes=None,
            memory_peak_bytes=sample.get("memory_peak_bytes"),
            tasks=sample.get("tasks"),
            returncode=record.get("returncode"),
            complete=record.get("complete"),
            cleanup_confirmed=record.get("cleanup_confirmed"),
            inspector_output_bytes=inspection.get("bytes")
            if isinstance(inspection, dict)
            else None,
            reason=str(reason)[:320] if reason is not None else None,
        )

    def _stage(
        self,
        name: str,
        command: tuple[str, ...],
        *,
        mounts: tuple[Mount, ...],
        environment: dict[str, str] | None,
        outputs: tuple[str, ...],
        expected_export_sha256: str | None,
        build_role: str | None = None,
    ) -> ProcessResult:
        if self.cancel_requested is not None and self.cancel_requested():
            raise ExecutionStopped(f"Verification cancelled before {name}")
        stage_root = self.request.destination / "work" / f"{self.counter:03d}-{name}"
        if name in self.stage_directories:
            raise NativeError("A named execution stage cannot be reused")
        stage_root.mkdir(parents=True, exist_ok=False, mode=0o700)
        self.stage_directories[name] = stage_root
        scratch = stage_root / "scratch"
        scratch.mkdir()
        build_mounts: tuple[Mount, ...] = ()
        role = build_role
        if role is None and name in {"candidate-build", "reference-build"}:
            role = name.removesuffix("-build")
        if role is not None:
            (scratch / "build" / "lib" / "lean").mkdir(parents=True)
            build_mounts = (Mount(scratch / "build", f"/inputs/proofs/{role}/.lake/build", True),)
        input_bindings: list[dict[str, object]] = []
        for mount in mounts:
            value = mount.source.lstat()
            if stat.S_ISREG(value.st_mode):
                input_bindings.append(
                    {
                        "destination": mount.destination,
                        "source": str(mount.source),
                        "sha256_before": _digest(mount.source),
                    }
                )
        if expected_export_sha256 is not None:
            bound = [
                row["sha256_before"]
                for row in input_bindings
                if row["destination"] == "/inputs/export.ndjson"
            ]
            if bound != [expected_export_sha256]:
                raise NativeError("Stage input differs from the frozen candidate export")
        stdout_path, stderr_path = stage_root / "stdout.bin", stage_root / "stderr.bin"
        with self._fresh_group() as group:
            observed: ProcessResult | None = None
            try:
                with stdout_path.open("xb") as stdout, stderr_path.open("xb") as stderr:
                    runner = run_sandboxed
                    if self.progress is not None or self.cancel_requested is not None:
                        runner = partial(
                            run_sandboxed,
                            progress=partial(self._progress, name)
                            if self.progress is not None
                            else None,
                            cancel_requested=self.cancel_requested,
                        )
                    observed = runner(
                        group,
                        command,
                        mounts=(Mount(scratch, "/work", True), *mounts, *build_mounts),
                        environment={
                            "LEAN_ABORT_ON_PANIC": "1",
                            "LEAN_NUM_THREADS": "1",
                            "LEAN_STACK_SIZE_KB": "16384",
                            **(environment or {}),
                        },
                        stdout=stdout,
                        stderr=stderr,
                    )
            except OSError:
                if observed is None:
                    raise
                errors = ";".join(filter(None, (observed.resource_error, "LOG_CLOSE_FAILED")))
                observed = replace(observed, complete=False, resource_error=errors)
            if not observed.complete:
                # Buffered writes may have reached the filesystem only in part.
                observed = replace(
                    observed,
                    log_bytes_retained=stdout_path.stat().st_size + stderr_path.stat().st_size,
                )
            binding_error: str | None = None
            for binding in input_bindings:
                current = Path(cast(str, binding["source"]))
                after = _digest(current)
                if after != binding["sha256_before"]:
                    binding_error = "A file-backed stage input changed during execution"
                    binding["input_changed"] = True
                binding["sha256_after"] = after
            record: dict[str, object] = {
                "name": name,
                "argv": list(observed.argv),
                "returncode": observed.returncode,
                "complete": observed.complete,
                "cleanup_confirmed": observed.cleanup_confirmed,
                "timed_out": observed.timed_out,
                "output_limit_exceeded": observed.output_limit_exceeded,
                "log_bytes_retained": observed.log_bytes_retained,
                "log_truncated": observed.log_truncated,
                "resource_error": observed.resource_error,
                "input_bindings": input_bindings,
                "input_binding_error": binding_error,
                "stdout_sha256": _digest(stdout_path),
                "stderr_sha256": _digest(stderr_path),
            }
            if observed.resource_sample is not None:
                sample = observed.resource_sample
                record["resources"] = {
                    "cpu_ms": sample.cpu_ms,
                    "memory_peak_bytes": sample.memory_peak_bytes,
                    "tasks": sample.tasks,
                    "memory_events": [list(row) for row in sample.memory_events],
                    "pid_max_events": sample.pid_max_events,
                }
            try:
                for output in outputs:
                    source_path = scratch / output
                    destination_path = self.request.destination / f"{name}-{output}"
                    with destination_path.open("xb") as stream:
                        count, digest, _, _ = evidence._read_artifact(
                            source_path, observation=False, destination=cast(BinaryIO, stream)
                        )
                        stream.flush()
                        os.fsync(stream.fileno())
                    record[output] = {
                        "bytes": count,
                        "sha256": digest,
                        "path": destination_path.name,
                    }
            finally:
                # Keep the actual process/log/resource record even when a required
                # output was never produced or cannot be collected safely.
                _write(stage_root / "record.json", _json_bytes(record))
                self.records.append(record)
            if binding_error is not None:
                raise NativeError(binding_error)
        self._account(self.request.destination)
        if self.checkpoint is not None and observed.cleanup_confirmed:
            self.checkpoint()
        return observed

    def check_extracted_sources(self, snapshot: SourceSnapshot, extracted: Path) -> None:
        """Independently rehash the actual extracted source after production."""
        for row in snapshot.files:
            path = extracted.joinpath(*PurePosixPath(row.path).parts)
            if _digest(path) != row.sha256:
                raise NativeError(f"Extracted source changed after isolation: {row.path}")


def _build_mounts(
    execution: _Execution, role: str, source_root: Path, *, isolated_lake: Path | None = None
) -> tuple[Mount, ...]:
    prepared = execution.prepared
    if isinstance(prepared, FrozenExport):
        raise NativeError("A frozen export cannot enter a build role")
    package = _package_root()
    mounts: list[Mount] = [
        Mount(Path("/opt/lean"), "/opt/lean"),
        Mount(package / "builder_driver.py", "/builder_driver.py"),
        Mount(package / "lean/Inventory.lean", "/inputs/Inventory.lean"),
        Mount(source_root, f"/inputs/proofs/{role}"),
        Mount(isolated_lake or source_root / ".lake", f"/inputs/proofs/{role}/.lake", True),
        Mount(execution.request.destination / f"{role}-config.json", "/inputs/project-config.json"),
    ]
    if isolated_lake is not None:
        (isolated_lake / "build").mkdir(parents=True)
        (isolated_lake / "packages").mkdir()
    if prepared.environment is not None:
        for selected in prepared.environment.packages:
            package_mount = f"/inputs/proofs/{role}/.lake/packages/{selected.name}"
            if isolated_lake is None:
                cache = (
                    execution.request.destination
                    / "work"
                    / role
                    / "cache"
                    / selected.name
                    / ".lake"
                )
            else:
                (isolated_lake / "packages" / selected.name).mkdir()
                cache = isolated_lake.parent / "cache" / selected.name / ".lake"
                (cache / "build").mkdir(parents=True)
                if selected.lake_origin is not None:
                    stage_lake_origin(selected, cache.parent / "git-config")
            mounts.extend(
                (
                    Mount(selected.path, package_mount),
                    Mount(cache, f"{package_mount}/.lake", True),
                    Mount(selected.build_root, f"{package_mount}/.lake/build"),
                )
            )
            if selected.lake_origin is not None:
                mounts.append(Mount(cache.parent / "git-config", f"{package_mount}/.git/config"))
    return tuple(mounts)


def _produce_export(execution: _Execution, role: str) -> ProcessResult:
    """A fresh role with no build execution and no writable compiled inputs."""
    prepared = execution.prepared
    if isinstance(prepared, FrozenExport):
        raise NativeError("A frozen export cannot enter a producer role")
    build = execution.stage_directories[role + "-build"] / "scratch" / "build" / "lib" / "lean"
    _inspect_compiled_tree(build)
    package = _package_root()
    mounts = [
        Mount(Path("/opt/lean"), "/opt/lean"),
        Mount(package / "producer_driver.py", "/producer_driver.py"),
        Mount(package / "lean", "/trusted-lean"),
        Mount(build, "/inputs/compiled"),
        Mount(execution.request.destination / f"{role}-config.json", "/inputs/project-config.json"),
    ]
    if prepared.environment is not None:
        mounts.extend(
            Mount(selected.build_library, f"/inputs/dependencies/{selected.name}")
            for selected in prepared.environment.packages
        )
    return execution.stage(
        role + "-export",
        ("/usr/bin/python3", "-I", "-B", "/producer_driver.py"),
        mounts=tuple(mounts),
        outputs=("inventory.json", "interfaces.json", "export.ndjson"),
    )


def _inspect_compiled_tree(root: Path) -> None:
    """Reject controller-resolved links in candidate-created compiled inputs.

    Runs after observed whole-build-cgroup cleanup. Never dereference candidate
    links in the controller's filesystem namespace when selecting a later bind.
    """

    def inspect(descriptor: int) -> None:
        with os.scandir(descriptor) as entries:
            for entry in entries:
                value = entry.stat(follow_symlinks=False)
                if stat.S_ISDIR(value.st_mode):
                    child = os.open(entry.name, source._DIR_FLAGS, dir_fd=descriptor)
                    try:
                        inspect(child)
                    finally:
                        os.close(child)
                elif not stat.S_ISREG(value.st_mode) or value.st_nlink != 1:
                    raise NativeError("Compiled inputs contain a link or special file")

    descriptor = source._open_directory(root)
    try:
        inspect(descriptor)
    except RecursionError as error:
        raise NativeError(
            "Compiled-input traversal exhausted controller recursion capacity"
        ) from error
    finally:
        os.close(descriptor)


def _prepare_build_tree(prepared: VerificationPreparation, role: str) -> Path:
    destination = prepared.request.destination
    root = destination / "work" / role / "source"
    root.parent.mkdir(parents=True, exist_ok=True)
    archive = destination / (
        "candidate-source.tar" if role == "candidate" else "reference-source.tar"
    )
    snapshot = prepared.snapshot if role == "candidate" else prepared.reference_snapshot
    source.extract_snapshot(archive, root, expected=snapshot)
    configuration = (
        prepared.configuration if role == "candidate" else prepared.reference_configuration
    )
    # Lake writes a missing manifest even for a dependency-free project. Stage
    # its deterministic empty lock before mounting the source read-only.
    if configuration.manifest is None:
        if configuration.dependencies:
            raise NativeError("Dependency-bearing projects require a frozen manifest")
        _write(
            root / "lake-manifest.json",
            _json_bytes(
                {
                    "version": "1.3.0",
                    "name": configuration.name,
                    "lakeDir": ".lake",
                    "packagesDir": ".lake/packages",
                    "fixedToolchain": True,
                    "packages": [],
                }
            ),
        )
    modules = list(_owned_modules(configuration, snapshot))
    aggregate = root / "_FormalCodeProjectRoot.lean"
    aggregate.write_text("".join(f"import {module}\n" for module in modules), encoding="utf-8")
    lake = root / ".lake"
    lake.mkdir()
    (lake / "build").mkdir()
    (lake / "packages").mkdir()
    if prepared.environment is not None:
        for selected in prepared.environment.packages:
            (lake / "packages" / selected.name).mkdir()
            cache = destination / "work" / role / "cache" / selected.name / ".lake" / "build"
            cache.mkdir(parents=True)
            if selected.lake_origin is not None:
                stage_lake_origin(selected, cache.parents[1] / "git-config")
    config = {
        "root_modules": modules,
        "target_declarations": list(prepared.targets),
        "protected_definitions": list(
            dict.fromkeys(prepared.protected + prepared.request.dependency_protected_definitions)
        ),
        "environment_packages": [row.name for row in configuration.dependencies],
        "max_output_bytes": prepared.request.inspector_bytes,
    }
    (destination / f"{role}-config.json").write_bytes(_json_bytes(config))
    return root


def _stream_json(path: Path) -> object:
    with path.open("rb") as stream:
        raw = stream.read()
    return json.loads(
        raw, object_pairs_hook=evidence._pairs, parse_constant=evidence._reject_constant
    )


def _plain_inventory(raw: bytes) -> object:
    return json.loads(raw)


def _endpoint_checked(prepared: VerificationPreparation, inspection: object) -> tuple[str, ...]:
    if type(inspection) is not dict:
        raise NativeError("Inspector object is required for checked target coverage")
    data = cast(dict[str, object], inspection)
    units = coverage.units(data.get("units"))
    if not set(prepared.targets) <= set(units):
        return ()
    return prepared.targets


def _reviewed_claim_artifacts(
    plan: ValidatedClaimPlan, parent: Path
) -> Iterator[tuple[PurePosixPath, str, bytes]]:
    selected = plan.to_dict()
    limits = selected["limits"]
    remaining = limits["artifact_aggregate_bytes"]
    files = {PurePosixPath("plan.json")}
    directories: set[PurePosixPath] = set()
    for row in selected["artifacts"]:
        relative = PurePosixPath(row["path"])
        if (
            relative.is_absolute()
            or ".." in relative.parts
            or not relative.parts
            or relative in files
            or relative in directories
            or any(parent in files for parent in relative.parents)
        ):
            raise RequestError("Unsafe or colliding reviewed claim artifact path")
        files.add(relative)
        directories.update(relative.parents)
        try:
            raw, digest = _read_bounded_file(
                parent.joinpath(*relative.parts), min(limits["artifact_bytes"], remaining)
            )
        except EvidenceError as error:
            raise RequestError(
                f"Cannot read reviewed claim artifact {row['artifact_id']}: {error}"
            ) from error
        if digest != row["sha256"]:
            raise RequestError(
                f"Reviewed claim artifact {row['artifact_id']} differs from the plan"
            )
        remaining -= len(raw)
        yield relative, row["artifact_id"], raw


def _stage_reviewed_claims(prepared: VerificationPreparation) -> None:
    """Bind independently supplied plan/artifacts before native effects."""
    if prepared.plan is None or prepared.request.claims is None:
        return
    destination = prepared.request.destination / "reviewed-claims"
    destination.mkdir(mode=0o700)
    _write(destination / "plan.json", prepared.plan.canonical_bytes)
    for relative, _, raw in _reviewed_claim_artifacts(
        prepared.plan, prepared.request.claims.parent
    ):
        path = destination.joinpath(*relative.parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        _write(path, raw)


def _claims_artifacts(prepared: VerificationPreparation) -> tuple[tuple[str, bytes], ...]:
    if prepared.plan is None:
        return ()
    parent = prepared.request.destination / "reviewed-claims"
    return tuple(
        (artifact_id, raw)
        for _, artifact_id, raw in _reviewed_claim_artifacts(prepared.plan, parent)
    )


def _bound_claim_readback(
    prepared: VerificationPreparation, path: Path, records: list[dict[str, object]]
) -> object:
    comparisons = [record for record in records if record["name"] == "comparison"]
    if len(comparisons) != 1:
        raise NativeError("Exactly one protected comparison must produce claim readback")
    record = comparisons[0]
    artifact = record.get("inspect.json")
    if (
        type(artifact) is not dict
        or artifact.get("path") != path.name
        or type(artifact.get("bytes")) is not int
        or not 0 < artifact["bytes"] <= prepared.request.inspector_bytes
        or record.get("input_binding_error") is not None
    ):
        raise NativeError("Protected comparison has no bound readback artifact")
    observed = _process_from_record(record)
    if _comparison_stage(observed) is not Stage.PASS or not _stage_can_continue(observed):
        raise NativeError("Protected comparison did not complete with trusted readback")
    with io.BytesIO() as buffer:
        _, digest, _, _ = evidence._read_artifact(
            path, observation=False, expected_size=artifact["bytes"], destination=buffer
        )
        if digest != artifact.get("sha256"):
            raise NativeError("Claim readback differs from the protected comparison artifact")
        inspection = json.loads(
            buffer.getvalue(),
            object_pairs_hook=evidence._pairs,
            parse_constant=evidence._reject_constant,
        )
    if type(inspection) is not dict or any(
        inspection.get(flag) is not True
        for flag in (
            "all_exported_axioms_checked",
            "binder_annotations_checked",
            "lossless_interface_observations_compared",
        )
    ):
        raise NativeError("Claim readback lacks the selected lossless comparison observations")
    return inspection


def _certificate_selection(plan: ValidatedClaimPlan) -> set[tuple[str, ...]]:
    selected = plan.to_dict()
    obligations = claim_closure.indexed(selected["obligations"], "obligation_id")
    return {
        claim_closure.certificate_endpoints(claim["certificate"], obligations)
        for claim in selected["claims"]
        if claim["certificate"] is not None
    }


def _compute_claim_assessment(
    prepared: VerificationPreparation,
    inspector_path: Path,
    records: list[dict[str, object]],
    facts: OutcomeFacts,
) -> bytes:
    """Authenticate current producer/context evidence before constructing facts."""
    assert prepared.plan is not None
    inspection = (
        _bound_claim_readback(prepared, inspector_path, records)
        if prepared.request_kind in _CURRENT_REQUEST_KINDS
        else _stream_json(inspector_path)
    )
    decoded = claim_readback.decode_claim_readback(
        prepared.plan,
        inspection,
        checked_endpoints=_endpoint_checked(prepared, inspection),
        protected_definitions=prepared.protected,
    )
    artifacts = _claims_artifacts(prepared)
    collection = claim_json.digest(records)
    false_boolean_equalities: tuple[str, ...] = ()
    certificate_joins: tuple[tuple[str, ...], ...] | None = None
    readback = cast(dict[str, object], inspection)
    if prepared.request_kind in (
        _CERTIFICATE_POLICY_REQUEST_KIND,
        *_EXACT_CERTIFICATE_REQUEST_KINDS,
    ):
        false_boolean_equalities = tuple(
            names(readback.get("false_boolean_equalities"), empty=True)
        )
    if prepared.request_kind in _EXACT_CERTIFICATE_REQUEST_KINDS:
        expected = _certificate_selection(prepared.plan)
        rows = readback.get("certificate_joins")
        if type(rows) is not list or len(rows) > len(expected):
            raise NativeError("Bounded certificate join inventory required")
        certificate_joins = tuple(tuple(names(row)) for row in rows)
        if not set(certificate_joins) <= expected:
            raise NativeError("Observed certificate join differs from the reviewed role selection")
    claim_facts = VerifiedClaimFacts(
        bindings=claim_json.dumps(prepared.plan.to_dict()["bindings"]),
        endpoints=decoded.endpoints,
        literals=decoded.literals,
        artifacts=artifacts,
        evidence_digests=tuple(_sha(raw) for _, raw in artifacts) + (collection,),
        attempt_id=prepared.run_id,
        collection_digest=collection,
        implementation_digest=prepared.implementation_digest,
        operational_complete=derive_outcome(facts).overall.value == "PASS",
        provenance="observed",
        endpoint_observations=decoded.endpoint_observations,
        false_boolean_equalities=false_boolean_equalities,
        certificate_joins=certificate_joins,
    )
    assessment = assess_claims(prepared.plan, claim_facts)
    raw = claim_json.dumps(
        {
            "kind": "NATIVE_CLAIM_ASSESSMENT_V1",
            "assessment_completeness": "COMPLETE",
            "history_integrity": "VERIFIED",
            "publication_status": "PENDING",
            "claim_assurance": assessment,
        }
    )
    if len(raw) > prepared.plan.to_dict()["limits"]["sidecar_bytes"]:
        raise NativeError("Claim sidecar exceeds the independently selected allowance")
    return raw


def _publish_claim_sidecar(destination: Path, raw: bytes) -> None:
    fd, name = tempfile.mkstemp(prefix=".claim-assessment-", dir=destination.parent)
    pending = Path(name)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        if _digest(pending) != _sha(raw):
            raise NativeError("Pending claim sidecar read-back differs")
        os.link(pending, destination, follow_symlinks=False)
    finally:
        pending.unlink(missing_ok=True)


def _coverage_scope(
    prepared: VerificationPreparation, candidate_export_sha256: str, reference_export_sha256: str
) -> dict[str, object]:
    request = prepared.request
    reference_modules = list(
        _owned_modules(prepared.reference_configuration, prepared.reference_snapshot)
    )
    layout = (
        {
            "candidate_modules": list(_owned_modules(prepared.configuration, prepared.snapshot)),
            "reference_modules": reference_modules,
        }
        if request.independent_reference_layout
        else {"selected_modules": reference_modules}
    )
    return {
        **layout,
        "targets": list(prepared.targets),
        "protected_definitions": list(prepared.protected),
        "dependency_protected_definitions": list(request.dependency_protected_definitions),
        "candidate_sources": {row.path: row.sha256 for row in prepared.snapshot.files},
        "reference_sources": {row.path: row.sha256 for row in prepared.reference_snapshot.files},
        "candidate_export_sha256": candidate_export_sha256,
        "reference_export_sha256": reference_export_sha256,
        "max_bytes": request.inspector_bytes,
    }


def _audit_config(prepared: VerificationPreparation | FrozenExport) -> dict[str, object]:
    return {
        "theorem_names": list(prepared.targets),
        "permitted_axioms": list(_PERMITTED_AXIOMS),
        "axiom_free_controls": list(prepared.request.axiom_free_controls),
    }


def _comparison_config(prepared: VerificationPreparation) -> dict[str, object]:
    config = {
        **_audit_config(prepared),
        "protected_definition_names": list(prepared.protected),
        "dependency_protected_definition_names": list(
            prepared.request.dependency_protected_definitions
        ),
        "definition_holes": [],
    }
    if prepared.request_kind in _EXACT_CERTIFICATE_REQUEST_KINDS and prepared.plan is not None:
        config["certificate_roles"] = sorted(_certificate_selection(prepared.plan))
    return config


def _independent_stage_bound(
    prepared: VerificationPreparation, records: list[dict[str, object]], stage: str
) -> bool:
    """Join each protected stage mount to its actual role producer and parser."""
    stages = {row["name"]: row for row in records}

    def digest(name: str, artifact: str) -> str:
        return cast(dict[str, str], stages[name][artifact])["sha256"]

    def matches(name: str, expected: dict[str, str]) -> bool:
        actual = [
            row
            for row in cast(list[dict[str, str]], stages[name]["input_bindings"])
            if row["destination"] in expected
        ]
        return (
            len(actual) == len(expected)
            and {row["destination"] for row in actual} == expected.keys()
            and all(
                row["sha256_before"] == expected[row["destination"]] == row["sha256_after"]
                for row in actual
            )
        )

    try:
        candidate = digest("candidate-export", "export.ndjson")
        reference = digest("reference-export", "export.ndjson")
        exports = {"/inputs/export.ndjson": candidate, "/inputs/reference.ndjson": reference}
        if stage == "strict-axiom-audit":
            return matches(
                stage,
                {
                    "/inputs/export.ndjson": candidate,
                    "/inputs/audit.json": _sha(_json_bytes(_audit_config(prepared))),
                },
            )
        if stage == "comparison":
            return matches(
                stage,
                {
                    **exports,
                    "/inputs/candidate-interfaces.json": digest(
                        "candidate-export", "interfaces.json"
                    ),
                    "/inputs/reference-interfaces.json": digest(
                        "reference-export", "interfaces.json"
                    ),
                    "/inputs/compare.json": _sha(_json_bytes(_comparison_config(prepared))),
                },
            )
        return (
            type(stages[stage].get("coverage.json")) is dict
            and matches("export-inventory", {"/inputs/export.ndjson": candidate})
            and matches("reference-export-inventory", {"/inputs/export.ndjson": reference})
            and matches(
                stage,
                {
                    **exports,
                    "/inputs/candidate-inventory.json": digest(
                        "candidate-export", "inventory.json"
                    ),
                    "/inputs/reference-inventory.json": digest(
                        "reference-export", "inventory.json"
                    ),
                    "/inputs/export-inventory.json": digest("export-inventory", "inspect.json"),
                    "/inputs/reference-export-inventory.json": digest(
                        "reference-export-inventory", "inspect.json"
                    ),
                    "/inputs/scope.json": _sha(
                        _json_bytes(_coverage_scope(prepared, candidate, reference))
                    ),
                },
            )
        )
    except (KeyError, TypeError):
        return False


def _strict_audit_argv(inspector_bytes: int) -> tuple[str, ...]:
    return (
        "/usr/bin/python3",
        "-I",
        "-B",
        "/inspector_driver.py",
        "proof-only",
        str(inspector_bytes),
    )


def execute_prepared(
    prepared: VerificationPreparation | FrozenExport,
    *,
    checkpoint: Callable[[], None] | None = None,
    progress: Callable[[str], None] | None = None,
    cancel_requested: Callable[[], bool] | None = None,
    work_time_remaining: Callable[[], float] | None = None,
) -> VerificationResult:
    """Execute the frozen request through the one ordinary shared operation."""
    request = prepared.request
    destination = request.destination
    export_only = isinstance(prepared, FrozenExport)
    request_document = _request_document(prepared)
    _write(destination / "request.json", _json_bytes(request_document))
    build = coverage_stage = strict = comparison = Stage.NOT_RUN
    checker_rows = tuple(CheckerObservation(name, Stage.NOT_RUN, None, False) for name in CHECKERS)
    claim_raw: bytes | None = None
    claim_readback_failed = False
    errors: list[str] = []
    confirmed_failure = False
    custody = False
    execution: _Execution | None = None
    try:
        execution = _Execution(
            prepared,
            checkpoint,
            progress=progress,
            cancel_requested=cancel_requested,
            work_time_remaining=work_time_remaining,
        )
        execution._account(destination)
        inspect_delegated_root(execution.root, request.allocation)
        export_path = destination / (
            _FROZEN_EXPORT_NAME if export_only else "candidate-export-export.ndjson"
        )
        inspector_mounts = (
            Mount(Path("/opt/lean"), "/opt/lean"),
            Mount(_package_root() / "inspector_driver.py", "/inspector_driver.py"),
            Mount(_package_root() / "lean", "/trusted-lean"),
            Mount(_package_root() / "lean/Inspect.lean", "/inputs/Inspect.lean"),
            Mount(export_path, "/inputs/export.ndjson"),
        )
        inspector_environment = {"LEAN_PATH": "/trusted-lean"}
        if isinstance(prepared, FrozenExport):
            assert request.export_sha256 is not None
            candidate_export_sha256 = request.export_sha256
        else:
            candidate_root = _prepare_build_tree(prepared, "candidate")
            if request.reference is not None:
                reference_root = _prepare_build_tree(prepared, "reference")
            else:
                reference_root = candidate_root
            candidate = execution.stage(
                "candidate-build",
                ("/usr/bin/python3", "-I", "-B", "/builder_driver.py", "candidate"),
                mounts=_build_mounts(execution, "candidate", candidate_root),
            )
            build = _candidate_build_stage(prepared, candidate)
            if build is not Stage.PASS:
                confirmed_failure = build is Stage.REJECTED
                raise ExecutionStopped("Candidate build did not complete")
            exported = _produce_export(execution, "candidate")
            if _result_stage(exported) is not Stage.PASS:
                raise ExecutionStopped(
                    "Trusted candidate inventory/interface/export did not complete"
                )
            candidate_export_record = execution.records[-1]
            candidate_export_sha256 = cast(
                dict[str, str], candidate_export_record["export.ndjson"]
            )["sha256"]
            reference_export_sha256 = candidate_export_sha256
            if request.reference is not None:
                reference = execution.stage(
                    "reference-build",
                    ("/usr/bin/python3", "-I", "-B", "/builder_driver.py", "reference"),
                    mounts=_build_mounts(execution, "reference", reference_root),
                )
                reference_build = _result_stage(reference)
                if reference_build is not Stage.PASS:
                    raise ExecutionStopped("Independent reference build did not complete")
                exported = _produce_export(execution, "reference")
                if _result_stage(exported) is not Stage.PASS:
                    raise ExecutionStopped(
                        "Trusted reference inventory/interface/export did not complete"
                    )
                reference_export_sha256 = cast(
                    dict[str, str], execution.records[-1]["export.ndjson"]
                )["sha256"]
            else:
                # The coverage check still reconciles the candidate against its
                # own export in proof-only mode. Reserve both retained role copies.
                copied_roles = ("inventory.json", "export.ndjson")
                identities = {
                    role: cast(dict[str, Any], candidate_export_record[role])
                    for role in copied_roles
                }
                copy_bytes = sum(row["bytes"] for row in identities.values())
                if execution.used_storage + copy_bytes > request.allocation.storage_bytes:
                    raise NativeError("Proof-only copies exceed the retained-storage allowance")
                for role, row in identities.items():
                    _stream_copy_verified(
                        destination / f"candidate-export-{role}",
                        destination / f"reference-export-{role}",
                        expected=(row["bytes"], row["sha256"]),
                    )
                execution._account(destination)
            inventory_command = (
                "/usr/bin/python3",
                "-I",
                "-B",
                "/inspector_driver.py",
                "inventory",
                str(execution.inspector),
            )
            inventory = execution.stage(
                "export-inventory",
                inventory_command,
                mounts=inspector_mounts,
                environment=inspector_environment,
                outputs=("inspect.json",),
                expected_export_sha256=(
                    candidate_export_sha256 if request.independent_reference_layout else None
                ),
            )
            if _result_stage(inventory) is not Stage.PASS:
                raise ExecutionStopped("Export parsing/inventory did not complete")
            reference_export = destination / "reference-export-export.ndjson"
            if request.independent_reference_layout:
                reference_inventory = execution.stage(
                    "reference-export-inventory",
                    inventory_command,
                    mounts=tuple(
                        Mount(reference_export, mount.destination)
                        if mount.destination == "/inputs/export.ndjson"
                        else mount
                        for mount in inspector_mounts
                    ),
                    environment=inspector_environment,
                    outputs=("inspect.json",),
                    expected_export_sha256=reference_export_sha256,
                )
                if _result_stage(reference_inventory) is not Stage.PASS:
                    raise ExecutionStopped("Reference export parsing/inventory did not complete")
            execution.check_extracted_sources(prepared.snapshot, candidate_root)
            execution.check_extracted_sources(prepared.reference_snapshot, reference_root)
            scope = _coverage_scope(prepared, candidate_export_sha256, reference_export_sha256)
            _write(destination / "coverage-scope.json", _json_bytes(scope))
            coverage_mounts: tuple[Mount, ...] = (
                Mount(_package_root(), "/trusted/formal_code"),
                Mount(
                    destination / "reference-export-inventory.json",
                    "/inputs/reference-inventory.json",
                ),
                Mount(
                    destination / "candidate-export-inventory.json",
                    "/inputs/candidate-inventory.json",
                ),
                Mount(
                    destination / "export-inventory-inspect.json", "/inputs/export-inventory.json"
                ),
                Mount(export_path, "/inputs/export.ndjson"),
                Mount(destination / "reference-export-export.ndjson", "/inputs/reference.ndjson"),
                Mount(destination / "coverage-scope.json", "/inputs/scope.json"),
            )
            if request.independent_reference_layout:
                coverage_mounts += (
                    Mount(
                        destination / "reference-export-inventory-inspect.json",
                        "/inputs/reference-export-inventory.json",
                    ),
                )
            covered = execution.stage(
                "coverage",
                (
                    "/usr/bin/python3",
                    "-I",
                    "-B",
                    "-c",
                    "import sys; sys.path.insert(0, '/trusted'); "
                    "from formal_code.coverage_driver import main; raise SystemExit(main())",
                ),
                mounts=coverage_mounts,
                environment={},
                outputs=("coverage.json",),
            )
            coverage_stage = _result_stage(covered, rejected_code=3)
            if request.independent_reference_layout and not _independent_stage_bound(
                prepared, execution.records, "coverage"
            ):
                coverage_stage = Stage.INCOMPLETE
                raise ExecutionStopped("Independent coverage lacks bound producer evidence")
            if coverage_stage is not Stage.PASS:
                confirmed_failure = coverage_stage is Stage.REJECTED
                raise ExecutionStopped("Complete source/export coverage was not established")
        _write(destination / "nanoda.json", nanoda_config())
        current_checkers: list[CheckerObservation] = []
        for name in CHECKERS:
            selected_nanoda = name == "nanoda" and request.nanoda_binary is not None
            tool_mounts: tuple[Mount, ...] = ()
            if selected_nanoda:
                path = destination / NANODA_BINARY_NAME
                if _digest(path) != prepared.implementation["tool:nanoda_bin"]:
                    raise NativeError("Staged Nanoda binary differs from the prepared identity")
                tool_mounts = (Mount(path, NANODA_SANDBOX_PATH),)
            checker = execution.stage(
                "checker-" + name,
                checker_argv(
                    name,
                    selected_nanoda=selected_nanoda,
                    lean_diagnostics=isinstance(prepared, FrozenExport)
                    and prepared.lean_diagnostics,
                ),
                mounts=(
                    Mount(Path("/opt/lean"), "/opt/lean"),
                    Mount(export_path, "/inputs/export.ndjson"),
                    Mount(destination / "nanoda.json", "/inputs/nanoda.json"),
                    *tool_mounts,
                ),
                expected_export_sha256=candidate_export_sha256,
            )
            stage = _checker_stage(prepared.request_kind, name, checker)
            current_checkers.append(
                CheckerObservation(name, stage, checker.returncode, checker.complete)
            )
            checker_rows = tuple(current_checkers) + tuple(
                CheckerObservation(other, Stage.NOT_RUN, None, False)
                for other in CHECKERS[len(current_checkers) :]
            )
            confirmed_failure |= stage is Stage.REJECTED
            if not _stage_can_continue(checker):
                raise ExecutionStopped(
                    f"Checker monitoring, evidence or cleanup incomplete: {name}"
                )
            if stage is not Stage.PASS:
                message = f"Required checker failed or was incomplete: {name}"
                if prepared.request_kind not in _CURRENT_REQUEST_KINDS:
                    raise ExecutionStopped(message)
                errors.append(message)
        # Preserve the separate upstream baseline on the matched path. An
        # adverse checker must not force another suite before the strict audit.
        if not export_only and not errors:
            upstream = execution.stage(
                "upstream-check",
                ("/usr/bin/python3", "-I", "-B", "/inspector_driver.py", "upstream-check"),
                mounts=inspector_mounts,
                environment=inspector_environment,
                expected_export_sha256=candidate_export_sha256,
            )
            if not _baseline_complete(upstream):
                raise ExecutionStopped("Upstream-check monitoring, evidence or cleanup incomplete")
        _write(destination / "audit.json", _json_bytes(_audit_config(prepared)))
        strict_result = execution.stage(
            "strict-axiom-audit",
            _strict_audit_argv(execution.inspector),
            mounts=(*inspector_mounts, Mount(destination / "audit.json", "/inputs/audit.json")),
            environment=inspector_environment,
            outputs=("inspect.json",),
            expected_export_sha256=candidate_export_sha256,
        )
        strict = _result_stage(strict_result)
        if not _stage_can_continue(strict_result) or (
            isinstance(prepared, VerificationPreparation)
            and request.independent_reference_layout
            and not _independent_stage_bound(prepared, execution.records, "strict-axiom-audit")
        ):
            strict = Stage.INCOMPLETE
            raise ExecutionStopped("Strict audit monitoring, evidence or cleanup incomplete")
        if strict is not Stage.PASS:
            confirmed_failure |= strict is Stage.REJECTED
            raise ExecutionStopped("Strict all-exported-axiom audit did not accept the export")
        if errors:
            raise ExecutionStopped("One or more required checkers did not accept the export")
        if isinstance(prepared, VerificationPreparation) and request.reference is not None:
            _write(destination / "comparison.json", _json_bytes(_comparison_config(prepared)))
            upstream_config = {
                "challenge_module": "",
                "solution_module": "",
                "theorem_names": list(prepared.targets),
                "definition_names": [],
                "permitted_axioms": list(_PERMITTED_AXIOMS),
            }
            _write(destination / "upstream.json", _json_bytes(upstream_config))
            compared = execution.stage(
                "comparison",
                (
                    "/usr/bin/python3",
                    "-I",
                    "-B",
                    "/inspector_driver.py",
                    "comparison",
                    str(execution.inspector),
                ),
                mounts=(
                    *inspector_mounts,
                    Mount(
                        destination / "reference-export-export.ndjson", "/inputs/reference.ndjson"
                    ),
                    Mount(destination / "comparison.json", "/inputs/compare.json"),
                    Mount(
                        destination / "candidate-export-interfaces.json",
                        "/inputs/candidate-interfaces.json",
                    ),
                    Mount(
                        destination / "reference-export-interfaces.json",
                        "/inputs/reference-interfaces.json",
                    ),
                ),
                environment=inspector_environment,
                outputs=("inspect.json",),
            )
            comparison = _comparison_stage(compared)
            if request.independent_reference_layout and not _independent_stage_bound(
                prepared, execution.records, "comparison"
            ):
                comparison = Stage.INCOMPLETE
                raise ExecutionStopped("Independent comparison lacks bound producer evidence")
            if comparison is not Stage.PASS:
                confirmed_failure = comparison is Stage.REJECTED
                raise ExecutionStopped(
                    "Protected theorem/definition comparison evidence is incomplete"
                    if comparison is Stage.INCOMPLETE
                    else "Protected theorem/definition comparison did not accept"
                )
            upstream = execution.stage(
                "upstream-comparator",
                ("/usr/bin/python3", "-I", "-B", "/inspector_driver.py", "upstream-comparator"),
                mounts=(
                    *inspector_mounts,
                    Mount(
                        destination / "reference-export-export.ndjson", "/inputs/reference.ndjson"
                    ),
                    Mount(destination / "upstream.json", "/inputs/upstream.json"),
                ),
                environment=inspector_environment,
            )
            if not _baseline_complete(upstream):
                raise ExecutionStopped(
                    "Upstream comparator monitoring, evidence or cleanup incomplete"
                )
            inspector_path = destination / "comparison-inspect.json"
        else:
            inspector_path = destination / "strict-axiom-audit-inspect.json"
        facts = OutcomeFacts(
            request.reference is not None,
            build,
            checker_rows,
            coverage_stage,
            strict,
            comparison,
            all(
                cast(int, record["returncode"]) == 0
                for record in execution.records
                if record["name"]
                in _core_stage_names(
                    request.reference is not None,
                    export_only=export_only,
                    independent_reference_layout=request.independent_reference_layout,
                )
            ),
            True,
            Cleanup.CONFIRMED
            if all(record["cleanup_confirmed"] is True for record in execution.records)
            else Cleanup.UNKNOWN,
            export_only=export_only,
        )
        if isinstance(prepared, VerificationPreparation):
            if prepared.plan is not None:
                try:
                    claim_raw = _compute_claim_assessment(
                        prepared, inspector_path, execution.records, facts
                    )
                except (ClaimError, EvidenceError, NativeError, OSError, ValueError) as error:
                    claim_readback_failed = True
                    errors.append(f"CLAIM_READBACK_INCOMPLETE: {type(error).__name__}: {error}")
            elif (
                prepared.targets
                and _endpoint_checked(prepared, _stream_json(inspector_path)) != prepared.targets
            ):
                raise ExecutionStopped(
                    "Selected target is absent from checked declaration coverage"
                )
        custody = True
    except ExecutionStopped as error:
        errors.append(str(error))
    except (NativeError, OSError, EvidenceError, ClaimError, ValueError) as error:
        errors.append(f"INCOMPLETE: {type(error).__name__}: {error}")
    cleanup = (
        Cleanup.CONFIRMED
        if execution is not None
        and execution.records
        and all(record["cleanup_confirmed"] is True for record in execution.records)
        else Cleanup.UNKNOWN
    )
    monitored = execution is not None and _monitoring_complete(
        execution.records, request_kind=prepared.request_kind
    )
    facts = OutcomeFacts(
        request.reference is not None,
        build,
        checker_rows,
        coverage_stage,
        strict,
        comparison,
        monitored and (confirmed_failure or (custody and (not errors or claim_readback_failed))),
        monitored and (confirmed_failure or (custody and (not errors or claim_readback_failed))),
        cleanup,
        export_only=export_only,
    )
    outcome = derive_outcome(facts)
    if claim_readback_failed:
        outcome = replace(outcome, overall=Verdict.INCOMPLETE, reason="CLAIM_READBACK_INCOMPLETE")
    document: dict[str, object] = {
        "kind": "NATIVE_VERIFICATION_RESULT_V1",
        "run_id": prepared.run_id,
        "verification": outcome.verification.value,
        "comparison": outcome.comparison.value,
        "cleanup": outcome.cleanup.value,
        "overall": outcome.overall.value,
        "reason": outcome.reason,
        "errors": errors,
        "stages": execution.records if execution is not None else [],
        "consumer_acceptance": "NOT_ASSERTED",
    }
    if export_only:
        document["scope"] = "EXPORT_VERIFIED"
    if claim_raw is not None:
        document["computed_claim_assessment_sha256"] = _sha(claim_raw)
        document["claim_disposition"] = cast(
            dict[str, object],
            cast(dict[str, object], claim_json.loads(claim_raw))["claim_assurance"],
        )["disposition"]
        try:
            published = cast(dict[str, object], claim_json.loads(claim_raw))
            published["publication_status"] = "PUBLISHED_VERIFIED"
            published_raw = claim_json.dumps(published)
            # Exactly one sidecar publication attempt. No ambiguous write is retried.
            _publish_claim_sidecar(destination / "claim-assessment.json", published_raw)
            claim_raw = published_raw
            document["published_claim_assessment_sha256"] = _sha(published_raw)
            document["published_claim_assessment_path"] = "claim-assessment.json"
        except (NativeError, OSError, ClaimError) as error:
            errors.append(f"PUBLICATION_INCOMPLETE: {type(error).__name__}: {error}")
            outcome = replace(
                outcome, overall=Verdict.INCOMPLETE, reason="CLAIM_PUBLICATION_INCOMPLETE"
            )
            document["overall"] = outcome.overall.value
            document["reason"] = outcome.reason
    document["errors"] = errors
    result_raw = _json_bytes(document)
    # Take the cancellation cutoff after encoding, before writing the result.
    # Signals during sidecar publication or result encoding still affect the outcome.
    if outcome.overall is Verdict.PASS and cancel_requested is not None and cancel_requested():
        errors.append(_LATE_CANCELLATION)
        outcome = replace(outcome, overall=Verdict.INCOMPLETE, reason="OPERATOR_CANCELLED")
        document["overall"] = outcome.overall.value
        document["reason"] = outcome.reason
        result_raw = _json_bytes(document)
    _write(destination / "result.json", result_raw)
    # Completion is never published beyond the selected retained-byte budget.
    if execution is not None:
        execution._account(destination)
    marker = _json_bytes(
        {
            "kind": "NATIVE_VERIFICATION_COMPLETION_V1",
            "request_sha256": _digest(destination / "request.json"),
            "result_sha256": _digest(destination / "result.json"),
            "complete_result_available": True,
        }
    )
    completion_fd = source._open_directory(destination)
    try:
        run._complete(completion_fd, marker)
    finally:
        os.close(completion_fd)
    return VerificationResult(
        destination, outcome, prepared.run_id, document, claim_raw, request_document, prepared.plan
    )


def verify_project(
    request: VerificationRequest,
    *,
    progress: Callable[[str], None] | None = None,
    cancel_requested: Callable[[], bool] | None = None,
) -> VerificationResult:
    prepared = (
        _prepare_frozen_export(request)
        if request.export_sha256 is not None
        else prepare_verification(request)
    )
    return execute_prepared(prepared, progress=progress, cancel_requested=cancel_requested)


def _core_stage_names(
    comparison: bool, *, export_only: bool = False, independent_reference_layout: bool = False
) -> frozenset[str]:
    if export_only:
        return frozenset({"strict-axiom-audit", *(f"checker-{name}" for name in CHECKERS)})
    names = {
        "candidate-build",
        "reference-build",
        "candidate-export",
        "reference-export",
        "export-inventory",
        "coverage",
        "strict-axiom-audit",
        "comparison",
        *(f"checker-{name}" for name in CHECKERS),
    }
    if independent_reference_layout:
        names.add("reference-export-inventory")
    if not comparison:
        names.discard("reference-build")
        names.discard("reference-export")
        names.discard("comparison")
    return frozenset(names)


def _process_from_record(record: dict[str, object]) -> ProcessResult:
    if type(record.get("argv")) is not list or not all(
        type(arg) is str and bool(arg) for arg in cast(list[object], record["argv"])
    ):
        raise NativeError("Invalid retained process argv")
    for name in (
        "complete",
        "cleanup_confirmed",
        "timed_out",
        "output_limit_exceeded",
        "log_truncated",
    ):
        if type(record.get(name)) is not bool:
            raise NativeError("Process evidence requires exact Boolean flags")
    code = record.get("returncode")
    if code is not None and (type(code) is not int):
        raise NativeError("Process return code is not an exact integer or null")
    retained = record.get("log_bytes_retained")
    if type(retained) is not int or retained < 0:
        raise NativeError("Invalid retained log-byte count")
    if record.get("resource_error") is not None and type(record.get("resource_error")) is not str:
        raise NativeError("Invalid retained resource error")
    resources = record.get("resources")
    sample: CgroupSample | None = None
    if resources is not None:
        if type(resources) is not dict:
            raise NativeError("Invalid retained process-resource record")
        selected = cast(dict[str, object], resources)
        for name in ("cpu_ms", "memory_peak_bytes", "tasks", "pid_max_events"):
            if type(selected.get(name)) is not int or cast(int, selected[name]) < 0:
                raise NativeError("Invalid retained process-resource counter")
        raw_events = selected.get("memory_events")
        if type(raw_events) is not list:
            raise NativeError("Invalid retained cgroup event inventory")
        events: list[tuple[str, int]] = []
        for raw in cast(list[object], raw_events):
            if (
                type(raw) is not list
                or len(raw) != 2
                or type(raw[0]) is not str
                or type(raw[1]) is not int
                or raw[1] < 0
            ):
                raise NativeError("Invalid retained cgroup event")
            events.append((raw[0], raw[1]))
        sample = CgroupSample(
            cast(int, selected["cpu_ms"]),
            cast(int, selected["memory_peak_bytes"]),
            cast(int, selected["tasks"]),
            tuple(events),
            cast(int, selected["pid_max_events"]),
        )
    return ProcessResult(
        tuple(cast(list[str], record["argv"])),
        cast(int | None, record["returncode"]),
        cast(bool, record["complete"]),
        cast(bool, record["cleanup_confirmed"]),
        cast(bool, record["timed_out"]),
        cast(bool, record["output_limit_exceeded"]),
        cast(int, record["log_bytes_retained"]),
        cast(bool, record["log_truncated"]),
        sample,
        cast(str | None, record["resource_error"]),
    )


def _validate_stage_record(
    prepared: VerificationPreparation | FrozenExport,
    directory: Path,
    expected: dict[str, object],
) -> dict[str, object]:
    try:
        actual = cast(dict[str, object], _stream_json(directory / "record.json"))
    except (OSError, ValueError) as error:
        raise NativeError("Stage record is missing or malformed") from error
    if not evidence._same_typed(actual, expected):
        raise NativeError("Compact result differs from the actual stage record")
    required = {
        "name",
        "argv",
        "returncode",
        "complete",
        "cleanup_confirmed",
        "timed_out",
        "output_limit_exceeded",
        "log_bytes_retained",
        "log_truncated",
        "resource_error",
        "input_bindings",
        "input_binding_error",
        "stdout_sha256",
        "stderr_sha256",
    }
    if not required <= actual.keys():
        raise NativeError("Retained stage record is missing required evidence")
    observed = _process_from_record(actual)
    log_bytes = 0
    for stream_name, digest_key in (
        ("stdout.bin", "stdout_sha256"),
        ("stderr.bin", "stderr_sha256"),
    ):
        path = directory / stream_name
        size, digest, _, _ = evidence._read_artifact(path, observation=False)
        if digest != actual[digest_key]:
            raise NativeError("Stage log differs from its recorded identity")
        log_bytes += size
    if (
        log_bytes != observed.log_bytes_retained
        or log_bytes > prepared.request.allocation.log_bytes
    ):
        raise NativeError("Stage log accounting differs from retained bytes")
    bindings = actual["input_bindings"]
    if type(bindings) is not list:
        raise NativeError("Invalid retained stage input bindings")
    for row in cast(list[dict[str, object]], bindings):
        if (
            type(row) is not dict
            or not {"destination", "source", "sha256_before", "sha256_after"} <= row.keys()
            or type(row["destination"]) is not str
            or type(row["source"]) is not str
            or not all(type(row[key]) is str for key in ("sha256_before", "sha256_after"))
            or ("input_changed" in row and row["input_changed"] is not True)
            or _digest(Path(row["source"])) != row["sha256_after"]
        ):
            raise NativeError("Stage input differs from its post-execution identity")
    if isinstance(prepared, FrozenExport):
        export_bindings = [
            row
            for row in cast(list[dict[str, object]], bindings)
            if row["destination"] == "/inputs/export.ndjson"
        ]
        export_digest = prepared.request.export_sha256
        if (
            len(export_bindings) != 1
            or export_bindings[0]["sha256_before"] != export_digest
            or export_bindings[0]["sha256_after"] != export_digest
        ):
            raise NativeError("Checker or audit is unbound from the frozen export")
        stage_name = cast(str, actual["name"])
        command = (
            checker_argv(
                stage_name.removeprefix("checker-"),
                selected_nanoda=prepared.request.nanoda_binary is not None,
                lean_diagnostics=prepared.lean_diagnostics,
            )
            if stage_name.startswith("checker-")
            else _strict_audit_argv(prepared.request.inspector_bytes)
        )
        if observed.argv[-len(command) - 1 :] != ("--", *command):
            raise NativeError("Retained checker or audit command differs from the selected command")
    if actual["name"] == "checker-nanoda" and prepared.request.nanoda_binary is not None:
        binary_rows = [
            row
            for row in cast(list[dict[str, object]], bindings)
            if row["destination"] == NANODA_SANDBOX_PATH
        ]
        digest = prepared.request.nanoda_binary.sha256
        if (
            len(binary_rows) != 1
            or binary_rows[0]["sha256_before"] != digest
            or binary_rows[0]["sha256_after"] != digest
        ):
            raise NativeError("Retained Nanoda stage lacks the selected binary identity")
    if actual["input_binding_error"] is not None and any(
        row.get("input_changed") is not True
        for row in cast(list[dict[str, object]], bindings)
        if row["sha256_before"] != row["sha256_after"]
    ):
        raise NativeError("Unlabeled changed stage input")
    for key, value in actual.items():
        if key not in {
            "name",
            "argv",
            "returncode",
            "complete",
            "cleanup_confirmed",
            "timed_out",
            "output_limit_exceeded",
            "log_bytes_retained",
            "log_truncated",
            "resource_error",
            "resources",
            "input_bindings",
            "input_binding_error",
            "stdout_sha256",
            "stderr_sha256",
        }:
            if key not in {
                "inventory.json",
                "interfaces.json",
                "export.ndjson",
                "inspect.json",
                "coverage.json",
            }:
                raise NativeError("Unknown retained stage record field")
            if type(value) is not dict:
                raise NativeError("Invalid retained stage artifact identity")
            row = cast(dict[str, object], value)
            if set(row) != {"bytes", "sha256", "path"} or type(row["path"]) is not str:
                raise NativeError("Closed stage artifact identity required")
            name = PurePosixPath(row["path"])
            if name.is_absolute() or ".." in name.parts or len(name.parts) != 1:
                raise NativeError("Unsafe retained stage artifact path")
            path = prepared.request.destination / row["path"]
            size, digest, _, _ = evidence._read_artifact(path, observation=False)
            if (size, digest) != (row["bytes"], row["sha256"]):
                raise NativeError("Stage artifact differs from retained identity")
    if observed.complete and (observed.log_truncated or observed.output_limit_exceeded):
        raise NativeError("Truncated stage output is labeled complete")
    return actual


def _replay_outcome(
    prepared: VerificationPreparation | FrozenExport, records: list[dict[str, object]]
) -> Outcome:
    export_only = isinstance(prepared, FrozenExport)
    indexed: dict[str, ProcessResult] = {}
    checker_stages: dict[str, Stage] = {}
    missing_inspection: set[str] = set()
    for record in records:
        name = record["name"]
        if type(name) is not str or name in indexed:
            raise NativeError("Duplicate or invalid retained stage name")
        indexed[name] = _process_from_record(record)
        if prepared.request_kind in _CURRENT_REQUEST_KINDS and not _inspector_evidence_present(
            record
        ):
            missing_inspection.add(name)
        if name.startswith("checker-"):
            checker_stages[name] = _checker_record_stage(prepared.request_kind, record)

    def observation(name: str) -> ProcessResult | None:
        return indexed.get(name)

    def stage(name: str) -> Stage:
        selected = observation(name)
        if selected is not None:
            if name in missing_inspection or (
                name in ("coverage", "strict-axiom-audit")
                and isinstance(prepared, VerificationPreparation)
                and prepared.request.independent_reference_layout
                and not _independent_stage_bound(prepared, records, name)
            ):
                return Stage.INCOMPLETE
            if isinstance(prepared, VerificationPreparation) and name == "candidate-build":
                return _candidate_build_stage(prepared, selected)
            if name in checker_stages:
                return checker_stages[name]
            if (
                name == "strict-axiom-audit"
                and prepared.request_kind in _CURRENT_REQUEST_KINDS
                and not _stage_can_continue(selected)
            ):
                return Stage.INCOMPLETE
        return (
            Stage.NOT_RUN
            if selected is None
            else _result_stage(selected, rejected_code=3 if name == "coverage" else 1)
        )

    build = stage("candidate-build")
    coverage_stage = stage("coverage")
    strict = stage("strict-axiom-audit")
    compared = observation("comparison")
    comparison = Stage.NOT_RUN
    if prepared.request.reference is not None and compared is not None:
        comparison = (
            Stage.INCOMPLETE
            if "comparison" in missing_inspection
            or (
                isinstance(prepared, VerificationPreparation)
                and prepared.request.independent_reference_layout
                and not _independent_stage_bound(prepared, records, "comparison")
            )
            else _comparison_stage(compared)
        )

    def checker_observation(name: str) -> CheckerObservation:
        selected = observation("checker-" + name)
        if selected is None:
            return CheckerObservation(name, Stage.NOT_RUN, None, False)
        return CheckerObservation(
            name, stage("checker-" + name), selected.returncode, selected.complete
        )

    checker_rows = tuple(checker_observation(name) for name in CHECKERS)
    core = _core_stage_names(
        prepared.request.reference is not None,
        export_only=export_only,
        independent_reference_layout=prepared.request.independent_reference_layout,
    )
    complete = _monitoring_complete(records, request_kind=prepared.request_kind)
    rejected = any(
        stage(name) is Stage.REJECTED
        for name in (
            "candidate-build",
            "coverage",
            "strict-axiom-audit",
            *(f"checker-{name}" for name in CHECKERS),
        )
    ) or (prepared.request.reference is not None and comparison is Stage.REJECTED)
    evidence_complete = complete and (
        rejected
        or (
            core <= indexed.keys()
            and all(stage(name) is Stage.PASS for name in core if name != "comparison")
            and (export_only or (build is Stage.PASS and coverage_stage is Stage.PASS))
            and strict is Stage.PASS
            and all(row.stage is Stage.PASS for row in checker_rows)
            and (prepared.request.reference is None or comparison is Stage.PASS)
        )
    )
    cleanup = (
        Cleanup.CONFIRMED
        if records and all(record["cleanup_confirmed"] is True for record in records)
        else Cleanup.UNKNOWN
    )
    facts = OutcomeFacts(
        prepared.request.reference is not None,
        build,
        checker_rows,
        coverage_stage,
        strict,
        comparison,
        evidence_complete,
        evidence_complete,
        cleanup,
        export_only=export_only,
    )
    return derive_outcome(facts)


def _snapshot_from_document(value: object, *, reference: bool = False) -> SourceSnapshot:
    if type(value) is not dict:
        raise NativeError("Invalid retained source snapshot")
    row = cast(dict[str, object], value)
    manifest_key = "reference_manifest" if reference else "source_manifest"
    metadata_key = "reference_metadata_sha256" if reference else "metadata_sha256"
    archive_key = "reference_archive_sha256" if reference else "source_archive_sha256"
    try:
        snapshot = SourceSnapshot(
            cast(str, row[archive_key]),
            tuple(
                SourceFile(
                    cast(str, item["path"]),
                    cast(int, item["size"]),
                    cast(str, item["sha256"]),
                    cast(int, item["mode"]),
                )
                for item in cast(list[dict[str, object]], row[manifest_key])
            ),
            tuple((pair[0], pair[1]) for pair in cast(list[list[str]], row[metadata_key])),
        )
        source._checked_records(snapshot)
        return snapshot
    except (KeyError, TypeError, ValueError) as error:
        raise NativeError("Malformed retained source snapshot") from error


def _preparation_from_document(
    document: dict[str, object], destination: Path
) -> VerificationPreparation | FrozenExport:
    try:
        selected = cast(dict[str, object], document["allocation"])
        allocation = Allocation(
            cast(int, selected["memory_bytes"]),
            cast(int, selected["supervisor_reserve_bytes"]),
            cast(int, selected["processes"]),
            cast(int, selected["cpu_quota_us"]),
            cast(int, selected["cpu_period_us"]),
            cast(float, selected["wall_seconds"]),
            cast(int, selected["log_bytes"]),
            cast(int, selected["storage_bytes"]),
        )
        inspector = cast(int, selected["inspector_bytes"])
        if type(inspector) is not int:
            raise NativeError("Invalid retained inspector capacity")
        identities = cast(dict[str, str], document["implementation"])
        nanoda = None
        if "nanoda_binary_sha256" in document:
            nanoda = NanodaBinary(
                destination / NANODA_BINARY_NAME, cast(str, document["nanoda_binary_sha256"])
            )
            if nanoda.sha256 != identities["tool:nanoda_bin"]:
                raise NativeError("Retained Nanoda selection differs from the tool identity")
            nanoda.read()
        if document["kind"] in {_EXPORT_REQUEST_KIND, _DIAGNOSTIC_EXPORT_REQUEST_KIND}:
            digest = document["export_sha256"]
            size = document["export_bytes"]
            if type(digest) is not str or re.fullmatch("[0-9a-f]{64}", digest) is None:
                raise NativeError("Malformed retained export identity")
            if type(size) is not int or not 0 < size <= allocation.storage_bytes:
                raise NativeError("Malformed retained export size")
            run_id = cast(str, document["run_id"])
            return FrozenExport(
                VerificationRequest(
                    project=destination / _FROZEN_EXPORT_NAME,
                    destination=destination,
                    allocation=allocation,
                    inspector_bytes=inspector,
                    run_id=run_id,
                    nanoda_binary=nanoda,
                    export_sha256=digest,
                ),
                run_id,
                identities,
                size,
                cast(str, document["kind"]),
                document["kind"] == _EXPORT_REQUEST_KIND
                and cast(dict[str, object], document["checker_commands"]).get("leanchecker")
                == list(checker_argv("leanchecker", lean_diagnostics=True)),
            )
        comparison = document["comparison_requested"] is True
        reference = Path("/comparison") if comparison else None
        claim_digest = document["claim_plan_sha256"]
        known_claim_kind = document["kind"] in _STRICT_CLAIM_REQUEST_KINDS
        independent_layout = document["kind"] == _INDEPENDENT_REFERENCE_REQUEST_KIND
        if independent_layout and not comparison:
            raise NativeError("Independent reference layout requires two retained source roles")
        if known_claim_kind and (claim_digest is None or reference is None):
            raise NativeError(
                "Strict claim requests require an independently selected plan and comparison"
            )
        plan: ValidatedClaimPlan | None = None
        if claim_digest is not None:
            if type(claim_digest) is not str:
                raise NativeError("Invalid retained claim-plan identity")
            plan = _read_plan(
                destination / "reviewed-claims" / "plan.json",
                strict_claim_inputs=known_claim_kind or independent_layout,
            )
            if _sha(plan.canonical_bytes) != claim_digest:
                raise NativeError("Staged claim plan differs from the request")
        request = VerificationRequest(
            project=Path("/candidate"),
            destination=destination,
            allocation=allocation,
            inspector_bytes=inspector,
            targets=tuple(cast(list[str], document["targets"])),
            protected_definitions=tuple(cast(list[str], document["protected_definitions"])),
            axiom_free_controls=tuple(cast(list[str], document["axiom_free_controls"])),
            dependency_protected_definitions=tuple(
                cast(list[str], document["dependency_protected_definitions"])
            ),
            reference=reference,
            independent_reference_layout=independent_layout,
            claims=(destination / "reviewed-claims" / "plan.json" if plan is not None else None),
            run_id=cast(str, document["run_id"]),
            nanoda_binary=nanoda,
        )
        return VerificationPreparation(
            request,
            cast(str, document["run_id"]),
            _configuration_from_document(document["candidate_configuration"]),
            _snapshot_from_document(document),
            _configuration_from_document(document["reference_configuration"]),
            _snapshot_from_document(document, reference=True),
            request.targets,
            request.protected_definitions,
            plan,
            None,
            identities,
            cast(str, document["implementation_digest"]),
            cast(str, document["environment_digest"]),
            cast(str, document["tool_identities_digest"]),
            cast(str, document["kind"]),
        )
    except (KeyError, TypeError, ValueError, OSError) as error:
        if isinstance(error, NativeError):
            raise
        raise NativeError("Malformed retained verification request") from error


def inspect_retained(destination: Path, *, expected_request: bytes) -> VerificationResult:
    """Inspect using an independently held expected request, never its own claim."""
    # Trusted expected bytes can contain both full source manifests. Their
    # size follows the selected inputs, independently of compact Modal receipts.
    if type(expected_request) is not bytes or not expected_request:
        raise NativeError("Independent expected request must be nonempty bytes")
    try:
        document = json.loads(
            expected_request.decode("utf-8"),
            object_pairs_hook=evidence._pairs,
            parse_constant=evidence._reject_constant,
        )
    except (UnicodeError, ValueError) as error:
        raise NativeError("Malformed independent expected request") from error
    if type(document) is not dict or document.get("kind") not in (
        _LEGACY_REQUEST_KIND,
        _BUILD_POLICY_REQUEST_KIND,
        *_CURRENT_REQUEST_KINDS,
    ):
        raise NativeError("Unexpected independent request version")
    prepared = _preparation_from_document(cast(dict[str, object], document), destination)
    if _json_bytes(_request_document(prepared)) != expected_request:
        raise NativeError("Independent request is not in canonical retained form")
    return inspect_verification(destination, prepared=prepared)


def inspect_verification(
    destination: Path, *, prepared: VerificationPreparation | FrozenExport
) -> VerificationResult:
    """Revalidate an exact retained run; never launch or repeat production."""
    if source._absolute(destination) != source._absolute(prepared.request.destination):
        raise NativeError("Inspection destination differs from the prepared result")
    request_document = _request_document(prepared)
    request_raw = _json_bytes(request_document)
    # Use the independent request length. Retained files need not be trusted
    # to have the size the writer selected.
    with (destination / "request.json").open("rb") as retained:
        for offset in range(0, len(request_raw), 1024**2):
            chunk = request_raw[offset : offset + 1024**2]
            if retained.read(len(chunk)) != chunk:
                raise NativeError("Retained request differs from the independent preparation")
        if retained.read(1):
            raise NativeError("Retained request differs from the independent preparation")
    export_only = isinstance(prepared, FrozenExport)
    if isinstance(prepared, FrozenExport):
        count, digest, _, _ = evidence._read_artifact(
            destination / _FROZEN_EXPORT_NAME,
            observation=False,
            expected_size=prepared.export_bytes,
        )
        if (count, digest) != (prepared.export_bytes, prepared.request.export_sha256):
            raise NativeError("Retained export differs from the independent request")
    else:
        evidence._read_artifact(
            destination / "candidate-source.tar",
            observation=False,
            snapshot=prepared.snapshot,
        )
        if prepared.request.reference is not None:
            evidence._read_artifact(
                destination / "reference-source.tar",
                observation=False,
                snapshot=prepared.reference_snapshot,
            )
    marker = cast(dict[str, object], _stream_json(destination / "complete.json"))
    document = cast(dict[str, object], _stream_json(destination / "result.json"))
    if (
        set(marker) != {"kind", "request_sha256", "result_sha256", "complete_result_available"}
        or marker.get("kind") != "NATIVE_VERIFICATION_COMPLETION_V1"
        or marker.get("complete_result_available") is not True
        or marker.get("request_sha256") != _sha(request_raw)
        or marker.get("result_sha256") != _digest(destination / "result.json")
        or document.get("kind") != "NATIVE_VERIFICATION_RESULT_V1"
        or document.get("run_id") != prepared.run_id
        or document.get("scope") != ("EXPORT_VERIFIED" if export_only else None)
    ):
        raise NativeError("Incomplete or substituted result publication")
    stages_value = document.get("stages")
    if type(stages_value) is not list:
        raise NativeError("Missing retained stage inventory")
    records: list[dict[str, object]] = []
    for index, value in enumerate(cast(list[object], stages_value)):
        if type(value) is not dict:
            raise NativeError("Invalid retained stage summary")
        expected = cast(dict[str, object], value)
        name = expected.get("name")
        allowed_stages = _core_stage_names(
            prepared.request.reference is not None,
            export_only=export_only,
            independent_reference_layout=prepared.request.independent_reference_layout,
        )
        if not export_only:
            allowed_stages |= {"upstream-check", "upstream-comparator"}
        if type(name) is not str or name not in allowed_stages:
            raise NativeError("Unknown retained stage name")
        directory = destination / "work" / f"{index:03d}-{name}"
        records.append(_validate_stage_record(prepared, directory, expected))
    outcome = _replay_outcome(prepared, records)
    publication_failed = document.get("reason") == "CLAIM_PUBLICATION_INCOMPLETE"
    readback_failed = document.get("reason") == "CLAIM_READBACK_INCOMPLETE"
    assessment_failed = publication_failed or readback_failed
    if readback_failed and (prepared.plan is None or outcome.comparison.value != "PASS"):
        raise NativeError("Claim readback failure lacks a selected comparison")
    if publication_failed and (
        prepared.plan is None
        or document.get("computed_claim_assessment_sha256") is None
        or "published_claim_assessment_sha256" in document
        or "published_claim_assessment_path" in document
    ):
        raise NativeError("Claim publication failure has inconsistent retained assessment state")
    errors = document.get("errors")
    cancelled = document.get("reason") == "OPERATOR_CANCELLED"
    if cancelled and (outcome.overall is not Verdict.PASS or errors != [_LATE_CANCELLATION]):
        raise NativeError("Late cancellation lacks completed underlying stage evidence")
    summary_incomplete = assessment_failed or cancelled
    if (
        type(errors) is not list
        or not all(type(error) is str for error in cast(list[object], errors))
        or (bool(errors) != (summary_incomplete or outcome.overall is not Verdict.PASS))
    ):
        raise NativeError("Missing or forged operational/adverse result history")
    if (
        document.get("verification") != outcome.verification.value
        or document.get("comparison") != outcome.comparison.value
        or document.get("cleanup") != outcome.cleanup.value
        or (
            not summary_incomplete
            and (
                document.get("overall") != outcome.overall.value
                or document.get("reason") != outcome.reason
            )
        )
        or (summary_incomplete and document.get("overall") != Verdict.INCOMPLETE.value)
        or document.get("consumer_acceptance") != "NOT_ASSERTED"
        or document.get("assurance_status", "INCOMPLETE") != "INCOMPLETE"
    ):
        raise NativeError("Advertised outcome differs from retained process evidence")
    claim_raw: bytes | None = None
    if (
        isinstance(prepared, VerificationPreparation)
        and prepared.plan is not None
        and not readback_failed
        and (
            outcome.overall is Verdict.PASS
            or document.get("computed_claim_assessment_sha256") is not None
        )
    ):
        computed = _compute_claim_assessment(
            prepared,
            destination / "comparison-inspect.json",
            records,
            OutcomeFacts(
                True,
                Stage.PASS,
                tuple(CheckerObservation(name, Stage.PASS, 0, True) for name in CHECKERS),
                Stage.PASS,
                Stage.PASS,
                Stage.PASS,
                outcome.overall is Verdict.PASS,
                outcome.overall is Verdict.PASS,
                outcome.cleanup,
            ),
        )
        if document.get("computed_claim_assessment_sha256") != _sha(computed):
            raise NativeError("Computed claim assessment differs from authenticated evidence")
        published = cast(dict[str, object], claim_json.loads(computed))
        published["publication_status"] = "PUBLISHED_VERIFIED"
        published_raw = claim_json.dumps(published)
        if document.get("published_claim_assessment_sha256") is not None:
            if document.get("published_claim_assessment_sha256") != _sha(published_raw):
                raise NativeError("Published claim sidecar identity differs")
            if _digest(destination / "claim-assessment.json") != _sha(published_raw):
                raise NativeError("Published claim sidecar bytes differ")
            claim_raw = published_raw
        else:
            if not publication_failed and destination.joinpath("claim-assessment.json").exists():
                raise NativeError("Unpublished claim sidecar was retained as though published")
            claim_raw = computed
        assurance = cast(dict[str, object], claim_json.loads(claim_raw))["claim_assurance"]
        expected_disposition = cast(dict[str, object], assurance)["disposition"]
        if document.get("claim_disposition") != expected_disposition:
            raise NativeError("Summary claim disposition differs from the actual assessment")
    elif (
        publication_failed
        or any(
            field in document
            for field in (
                "computed_claim_assessment_sha256",
                "published_claim_assessment_sha256",
                "published_claim_assessment_path",
                "claim_disposition",
            )
        )
        or destination.joinpath("claim-assessment.json").exists()
    ):
        raise NativeError("Unassessed result acquired claim-assessment evidence")
    if summary_incomplete:
        outcome = replace(outcome, overall=Verdict.INCOMPLETE, reason=cast(str, document["reason"]))
    return VerificationResult(
        destination, outcome, prepared.run_id, document, claim_raw, request_document, prepared.plan
    )
