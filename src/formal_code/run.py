"""One offline synthetic path through source, evidence and atomic publication.

This module never executes Lean or a checker and never contacts a provider.
Caller-supplied stage facts are synthetic test observations. Completion records
are local fixture records, not authenticated verification receipts. The selected
source, expected request and private destination must remain quiescent.
"""

from __future__ import annotations

import hashlib
import json
import os
import secrets
from dataclasses import dataclass, replace
from pathlib import Path
from typing import BinaryIO, cast

from formal_code import claim_json, evidence, source
from formal_code.checkers import CHECKERS, checker_argv, nanoda_config
from formal_code.claim_closure import ValidatedClaimPlan, VerifiedClaimFacts, assess_claims
from formal_code.config import discover
from formal_code.evidence import EvidenceError, ExpectedContext, FixtureValidation
from formal_code.outcomes import Outcome, OutcomeFacts, derive_outcome

_CONTROL_MAX_BYTES = 1024 * 1024  # Closed local records only, not bulk inventories.
_ROLE_FILES = {
    "source_archive": "source.tar",
    "source_manifest": "source-manifest.json",
    "observation": "observation.json",
    "comparison_scope": "scope.json",
}


@dataclass(frozen=True, slots=True)
class OfflineClaims:
    """Independently retained synthetic inputs; this type authenticates nothing."""

    plan: ValidatedClaimPlan
    facts: VerifiedClaimFacts


@dataclass(frozen=True, slots=True)
class OfflineRequest:
    run_id: str
    expected: ExpectedContext
    facts: OutcomeFacts
    claims: OfflineClaims | None = None


@dataclass(frozen=True, slots=True)
class OfflineResult:
    request: OfflineRequest
    outcome: Outcome
    validation: FixtureValidation = FixtureValidation.MATCH
    claim_assessment: bytes | None = None


def _encode(value: object) -> bytes:
    try:
        raw = (
            json.dumps(
                value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False
            )
            + "\n"
        ).encode("utf-8")
    except (ValueError, TypeError, UnicodeError, RecursionError) as error:
        raise EvidenceError("Invalid offline control record") from error
    if len(raw) > _CONTROL_MAX_BYTES:
        raise EvidenceError("Offline control record exceeds its protocol limit")
    return raw


def _outcome_document(outcome: Outcome) -> dict[str, str]:
    return {
        "verification": outcome.verification.value,
        "comparison": outcome.comparison.value,
        "cleanup": outcome.cleanup.value,
        "overall": outcome.overall.value,
        "reason": outcome.reason,
    }


def _request_document(request: OfflineRequest) -> dict[str, object]:
    if (
        type(request) is not OfflineRequest
        or type(request.facts) is not OutcomeFacts
        or type(request.expected) is not ExpectedContext
    ):
        raise EvidenceError("An independently selected offline request is required")
    if (
        type(request.run_id) is not str
        or len(request.run_id) != 32
        or any(c not in "0123456789abcdef" for c in request.run_id)
    ):
        raise EvidenceError("Invalid offline run identity")
    outcome = derive_outcome(request.facts)
    if outcome.reason == "INVALID_FACTS":
        raise EvidenceError("Invalid synthetic stage facts")
    facts = request.facts
    if facts.comparison_requested is not (request.expected.comparison_scope_sha256 is not None):
        raise EvidenceError("Synthetic facts differ from selected comparison scope")
    document: dict[str, object] = {
        "kind": "SYNTHETIC_OFFLINE_REQUEST",
        "run_id": request.run_id,
        "context": evidence._context(request.expected),
        "checker_commands": {name: list(checker_argv(name)) for name in CHECKERS},
        "nanoda_config_sha256": hashlib.sha256(nanoda_config()).hexdigest(),
        "synthetic_facts": {
            "comparison_requested": facts.comparison_requested,
            "build": facts.build.value,
            "coverage": facts.coverage.value,
            "strict_axiom_audit": facts.strict_axiom_audit.value,
            "comparison": facts.comparison.value,
            "evidence_complete": facts.evidence_complete,
            "custody_confirmed": facts.custody_confirmed,
            "cleanup": facts.cleanup.value,
            "checkers": [
                {
                    "name": row.name,
                    "stage": row.stage.value,
                    "returncode": row.returncode,
                    "complete": row.complete,
                }
                for row in facts.checkers
            ],
        },
    }

    if request.claims is not None:
        document["claims"] = _claim_identity(request)
    return document


def _claim_identity(request: OfflineRequest) -> dict[str, str]:
    selected = request.claims
    if (
        type(selected) is not OfflineClaims
        or type(selected.plan) is not ValidatedClaimPlan
        or type(selected.facts) is not VerifiedClaimFacts
    ):
        raise EvidenceError("An immutable selected claim plan and synthetic facts are required")
    plan = selected.plan.to_dict()
    facts = selected.facts
    options = {option.name: option.value for option in request.expected.configuration.options}
    if (
        plan["bindings"]["source_bundle_digest"] != request.expected.snapshot.archive_sha256
        or plan["bindings"]["lean_options_digest"] != claim_json.digest(options)
        or facts.bindings != claim_json.dumps(plan["bindings"])
        or facts.attempt_id != request.run_id
    ):
        raise EvidenceError(
            "Claim selection differs from source, options, bindings or run identity"
        )
    inventory: dict[str, object] = {
        "bindings": hashlib.sha256(facts.bindings).hexdigest(),
        "endpoints": list(facts.endpoints),
        "literals": [[name, hashlib.sha256(raw).hexdigest()] for name, raw in facts.literals],
        "artifacts": [[name, hashlib.sha256(raw).hexdigest()] for name, raw in facts.artifacts],
        "endpoint_observations": [
            [name, hashlib.sha256(raw).hexdigest()] for name, raw in facts.endpoint_observations
        ],
        "evidence_digests": list(facts.evidence_digests),
        "attempt_id": facts.attempt_id,
        "collection_digest": facts.collection_digest,
        "implementation_digest": facts.implementation_digest,
        "operational_complete": facts.operational_complete,
        "provenance": facts.provenance,
        "historical_evidence": list(facts.historical_evidence),
    }
    if facts.false_boolean_equalities:
        inventory["false_boolean_equalities"] = list(facts.false_boolean_equalities)
    if facts.certificate_joins is not None:
        inventory["certificate_joins"] = [list(row) for row in facts.certificate_joins]
    return {
        "plan_sha256": hashlib.sha256(selected.plan.canonical_bytes).hexdigest(),
        "synthetic_observations_sha256": claim_json.digest(inventory),
    }


def _claim_assessment(request: OfflineRequest) -> bytes | None:
    if request.claims is None:
        return None
    _claim_identity(request)
    selected = request.claims
    facts = replace(
        selected.facts,
        operational_complete=selected.facts.operational_complete
        and derive_outcome(request.facts).overall.value == "PASS",
    )
    assessment = assess_claims(selected.plan, facts)
    raw = claim_json.dumps({"kind": "SYNTHETIC_CLAIM_ASSESSMENT", "claim_assurance": assessment})
    if len(raw) > selected.plan.to_dict()["limits"]["sidecar_bytes"]:
        raise EvidenceError("Selected claim sidecar allowance cannot cover the complete wrapper")
    return raw


class _ExpectedClaimBytes:
    """Compare a streamed sidecar to recomputed bytes without capturing bulk data."""

    def __init__(self, expected: bytes) -> None:
        self.expected = expected
        self.position = 0

    def write(self, chunk: bytes) -> int:
        end = self.position + len(chunk)
        if self.expected[self.position : end] != chunk:
            raise EvidenceError("Claim sidecar differs from independently recomputed assessment")
        self.position = end
        return len(chunk)


def _check_claim_file(root: Path, expected: bytes) -> None:
    comparison = _ExpectedClaimBytes(expected)
    count, _, _, _ = evidence._read_artifact(
        root / "claim-assessment.json", observation=False, destination=cast(BinaryIO, comparison)
    )
    if count != len(expected) or comparison.position != len(expected):
        raise EvidenceError("Claim sidecar is truncated")


def _open_output(fd: int, name: str) -> BinaryIO:
    descriptor = os.open(
        name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600, dir_fd=fd
    )
    return os.fdopen(descriptor, "wb")


def _write_control(fd: int, name: str, raw: bytes) -> None:
    with _open_output(fd, name) as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())


def _sync_directory(fd: int) -> None:
    os.fsync(fd)  # Unsupported sync fails closed; no durability fallback.


def _paths(root: Path, comparison: bool) -> tuple[tuple[str, Path], ...]:
    return tuple(
        (role, root / filename)
        for role, filename in sorted(_ROLE_FILES.items())
        if comparison or role != "comparison_scope"
    )


def _manifest(paths: tuple[tuple[str, Path], ...]) -> dict[str, object]:
    rows = []
    for role, path in paths:
        size, digest, _, _ = evidence._read_artifact(path, observation=False)
        rows.append({"role": role, "size": size, "sha256": digest})
    return {"artifacts": rows}


def _result_document(request: OfflineRequest, claim_raw: bytes | None = None) -> dict[str, object]:
    result: dict[str, object] = {
        "kind": "SYNTHETIC_OFFLINE_RESULT",
        "run_id": request.run_id,
        "fixture_validation": FixtureValidation.MATCH.value,
        "outcome_from_synthetic_facts": _outcome_document(derive_outcome(request.facts)),
    }

    if request.claims is not None:
        if claim_raw is None:
            raise EvidenceError("Selected claim assessment missing")
        result["claim_assessment_sha256"] = hashlib.sha256(claim_raw).hexdigest()
        result["claim_disposition_from_synthetic_facts"] = cast(
            dict[str, object],
            cast(dict[str, object], claim_json.loads(claim_raw, max_bytes=8 * 1024**2))[
                "claim_assurance"
            ],
        )["disposition"]
    return result


def _complete(fd: int, marker: bytes) -> None:
    pending = ".completion.pending"
    _write_control(fd, pending, marker)
    _sync_directory(fd)
    os.link(pending, "complete.json", src_dir_fd=fd, dst_dir_fd=fd, follow_symlinks=False)
    try:
        os.unlink(pending, dir_fd=fd)
        _sync_directory(fd)
    except BaseException:
        # A reported persistence failure must not leave an accepted completion.
        os.unlink("complete.json", dir_fd=fd)
        raise


def prepare_offline_fixture(
    project: Path,
    destination: Path,
    *,
    tool_sha256: str,
    argv: tuple[str, ...],
    facts: OutcomeFacts,
    comparison_scope: Path | None = None,
    auxiliary_files: tuple[str, ...] = (),
    run_id: str | None = None,
    claims: OfflineClaims | None = None,
) -> OfflineResult:
    """Create a new private synthetic result, with completion published last.

    There is one caller operation. Failed partial directories are retained and
    cannot be retried or overwritten implicitly; choose an explicitly new run.
    The returned outcome is derived from supplied synthetic facts, not execution.
    """
    source._capabilities()
    root = source._absolute(destination)
    source._path(root.name)
    project_path = source._absolute(project)
    if os.path.commonpath((project_path, root)) == str(project_path):
        raise EvidenceError("Offline result must be outside the candidate project")
    if comparison_scope is not None:
        scope_path = source._absolute(comparison_scope)
        if os.path.commonpath((root, scope_path)) == str(root):
            raise EvidenceError("Selected comparison scope must be outside the result directory")
    parent_fd = source._open_directory(root.parent)
    fd = None
    try:
        os.mkdir(root.name, 0o700, dir_fd=parent_fd)
        fd = os.open(root.name, source._DIR_FLAGS, dir_fd=parent_fd)
        root_identity = source._directory_identity(os.fstat(fd))
        _sync_directory(parent_fd)
        configuration = discover(project)
        snapshot = source.snapshot_project(
            project,
            root / "source.tar",
            configuration=configuration,
            auxiliary_files=auxiliary_files,
        )
        with _open_output(fd, "source-manifest.json") as stream:
            for chunk in evidence.source_manifest_chunks(snapshot):
                stream.write(chunk)
            stream.flush()
            os.fsync(stream.fileno())
        scope_digest = None
        if comparison_scope is not None:
            with _open_output(fd, "scope.json") as stream:
                _, scope_digest, _, _ = evidence._read_artifact(
                    comparison_scope, observation=False, destination=stream
                )
                stream.flush()
                os.fsync(stream.fileno())
        expected = ExpectedContext(snapshot, configuration, tool_sha256, argv, scope_digest)
        request = OfflineRequest(
            secrets.token_hex(16) if run_id is None else run_id, expected, facts, claims
        )
        request_raw = _encode(_request_document(request))
        _write_control(fd, "request.json", request_raw)
        _write_control(fd, "observation.json", _encode(evidence._context(expected)))
        paths = _paths(root, comparison_scope is not None)
        manifest = _manifest(paths)
        manifest_raw = _encode(manifest)
        _write_control(fd, "manifest.json", manifest_raw)
        evidence.validate_fixture(expected=expected, manifest=manifest, artifacts=paths)
        claim_raw = _claim_assessment(request)
        if claim_raw is not None:
            _write_control(fd, "claim-assessment.json", claim_raw)
            _check_claim_file(root, claim_raw)
        result_raw = _encode(_result_document(request, claim_raw))
        _write_control(fd, "result.json", result_raw)
        current = os.stat(root.name, dir_fd=parent_fd, follow_symlinks=False)
        if source._directory_identity(current) != root_identity:
            raise EvidenceError("Offline destination changed before completion")
        marker = _encode(
            {
                "kind": "SYNTHETIC_OFFLINE_COMPLETION",
                "request_sha256": hashlib.sha256(request_raw).hexdigest(),
                "manifest_sha256": hashlib.sha256(manifest_raw).hexdigest(),
                "result_sha256": hashlib.sha256(result_raw).hexdigest(),
            }
        )
        _complete(fd, marker)
        return OfflineResult(request, derive_outcome(facts), claim_assessment=claim_raw)
    except (OSError, source.SnapshotError) as error:
        raise EvidenceError(f"Offline preparation incomplete: {error}") from error
    finally:
        if fd is not None:
            os.close(fd)
        os.close(parent_fd)


def _read_control(path: Path) -> tuple[bytes, object]:
    _, _, _, raw = evidence._read_artifact(path, observation=True)
    try:
        return raw, json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=evidence._pairs,
            parse_constant=evidence._reject_constant,
        )
    except (UnicodeError, ValueError, RecursionError) as error:
        raise EvidenceError("Invalid offline control record") from error


def inspect_offline_fixture(destination: Path, *, request: OfflineRequest) -> OfflineResult:
    """Freshly revalidate local synthetic bytes against a separately kept request.

    An arbitrary copied PASS or self-consistent completion cannot supply its own
    expected request. No authenticated provider acquisition is claimed here.
    """
    root = source._absolute(destination)
    expected_request = _encode(_request_document(request))
    claim_raw = _claim_assessment(request)
    if claim_raw is not None:
        _check_claim_file(root, claim_raw)
    marker_raw, marker = _read_control(root / "complete.json")
    request_raw, _ = _read_control(root / "request.json")
    manifest_raw, manifest = _read_control(root / "manifest.json")
    result_raw, result = _read_control(root / "result.json")
    expected_marker = {
        "kind": "SYNTHETIC_OFFLINE_COMPLETION",
        "request_sha256": hashlib.sha256(request_raw).hexdigest(),
        "manifest_sha256": hashlib.sha256(manifest_raw).hexdigest(),
        "result_sha256": hashlib.sha256(result_raw).hexdigest(),
    }
    if (
        request_raw != expected_request
        or not evidence._same_typed(marker, expected_marker)
        or marker_raw != _encode(expected_marker)
        or not evidence._same_typed(result, _result_document(request, claim_raw))
    ):
        raise EvidenceError("Offline completion differs from independently selected request")
    evidence.validate_fixture(
        expected=request.expected,
        manifest=manifest,
        artifacts=_paths(root, request.expected.comparison_scope_sha256 is not None),
    )
    return OfflineResult(request, derive_outcome(request.facts), claim_assessment=claim_raw)
