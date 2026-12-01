"""Pure outcome derivation from already classified, trusted observations.

This module does not run or authenticate a checker, audit, comparison, receipt,
provider or cleanup operation. In particular a constructed PASS is synthetic
unless the caller has independently established the observations and their
provenance. REJECTED means a conclusive, classified rejection; an unexplained
nonzero exit or resource event is not REJECTED.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from formal_code.checkers import CHECKERS, all_six_succeeded


class Stage(Enum):
    """A trusted observation of a required stage, not a process exit code."""

    PASS = "PASS"
    REJECTED = "REJECTED"
    NOT_RUN = "NOT_RUN"
    INCOMPLETE = "INCOMPLETE"
    OUT_OF_MEMORY = "OUT_OF_MEMORY"
    TIMED_OUT = "TIMED_OUT"
    INTERRUPTED = "INTERRUPTED"
    UNKNOWN_FAILURE = "UNKNOWN_FAILURE"


class Verdict(Enum):
    PASS = "PASS"
    FAIL = "FAIL"
    INCOMPLETE = "INCOMPLETE"


class Comparison(Enum):
    PASS = "PASS"
    FAIL = "FAIL"
    INCOMPLETE = "INCOMPLETE"
    NOT_REQUESTED = "NOT_REQUESTED"


class Cleanup(Enum):
    CONFIRMED = "CONFIRMED"
    UNKNOWN = "UNKNOWN"


@dataclass(frozen=True, slots=True)
class CheckerObservation:
    name: str
    stage: Stage
    returncode: int | None
    complete: bool


@dataclass(frozen=True, slots=True)
class OutcomeFacts:
    """Facts established outside this pure reducer by the trusted workflow.

    The selected request owns comparison scope. Evidence means required
    verification/rejection evidence was validated; custody means the result's
    acquisition and retention are established. These Booleans are observations,
    not an implementation of either validation or authenticated custody.
    """

    comparison_requested: bool
    build: Stage
    checkers: tuple[CheckerObservation, ...]
    coverage: Stage
    strict_axiom_audit: Stage
    comparison: Stage
    evidence_complete: bool
    custody_confirmed: bool
    cleanup: Cleanup
    export_only: bool = False


@dataclass(frozen=True, slots=True)
class Outcome:
    verification: Verdict
    comparison: Comparison
    cleanup: Cleanup
    overall: Verdict
    reason: str


_OPERATIONAL = frozenset(
    {
        Stage.INCOMPLETE,
        Stage.OUT_OF_MEMORY,
        Stage.TIMED_OUT,
        Stage.INTERRUPTED,
        Stage.UNKNOWN_FAILURE,
    }
)


def _invalid(facts: object) -> Outcome:
    if type(facts) is not OutcomeFacts:
        return Outcome(
            Verdict.INCOMPLETE,
            Comparison.INCOMPLETE,
            Cleanup.UNKNOWN,
            Verdict.INCOMPLETE,
            "INVALID_FACTS",
        )
    cleanup = facts.cleanup if type(facts.cleanup) is Cleanup else Cleanup.UNKNOWN
    # Malformed unrelated fields must not erase an independently classified
    # negative. They do still prevent an overall completed operation.
    verification = Verdict.INCOMPLETE
    if facts.build is Stage.REJECTED or (
        facts.build is Stage.PASS
        and (facts.coverage is Stage.REJECTED or facts.strict_axiom_audit is Stage.REJECTED)
    ):
        verification = Verdict.FAIL
    if facts.build is Stage.PASS and type(facts.checkers) is tuple:
        rows = [row for row in facts.checkers if type(row) is CheckerObservation]
        for row in rows:
            if (
                type(row.name) is str
                and row.name in CHECKERS
                and sum(type(other.name) is str and other.name == row.name for other in rows) == 1
                and row.stage is Stage.REJECTED
                and type(row.returncode) is int
                and row.returncode > 0
                and row.complete is True
            ):
                verification = Verdict.FAIL
    comparison = (
        Comparison.FAIL
        if facts.comparison_requested is True and facts.comparison is Stage.REJECTED
        else Comparison.NOT_REQUESTED
        if facts.comparison_requested is False and facts.comparison is Stage.NOT_RUN
        else Comparison.INCOMPLETE
    )
    return Outcome(verification, comparison, cleanup, Verdict.INCOMPLETE, "INVALID_FACTS")


def derive_outcome(facts: object) -> Outcome:
    """Derive a conservative outcome; malformed observations cannot pass.

    All named checker observations, strict audit and coverage are fixed
    requirements; a caller cannot choose a weaker checker set. For a known
    conclusive rejection, later stages may be explicitly NOT_RUN. Independently
    unresolved operational events, evidence, custody or cleanup still make the
    overall operation INCOMPLETE while retaining the negative verification fact.
    """
    if type(facts) is not OutcomeFacts:
        return _invalid(facts)
    if (
        type(facts.comparison_requested) is not bool
        or type(facts.export_only) is not bool
        or type(facts.evidence_complete) is not bool
        or type(facts.custody_confirmed) is not bool
        or type(facts.cleanup) is not Cleanup
        or type(facts.checkers) is not tuple
        or any(
            type(s) is not Stage
            for s in (facts.build, facts.coverage, facts.strict_axiom_audit, facts.comparison)
        )
    ):
        return _invalid(facts)
    if any(type(row) is not CheckerObservation for row in facts.checkers):
        return _invalid(facts)
    if any(
        type(row.name) is not str
        or type(row.stage) is not Stage
        or (row.returncode is not None and type(row.returncode) is not int)
        or type(row.complete) is not bool
        for row in facts.checkers
    ):
        return _invalid(facts)
    if len(facts.checkers) != len(CHECKERS) or {row.name for row in facts.checkers} != set(
        CHECKERS
    ):
        return _invalid(facts)
    for row in facts.checkers:
        if row.stage is Stage.PASS and (
            type(row.returncode) is not int or row.returncode != 0 or not row.complete
        ):
            return _invalid(facts)
        if row.stage is Stage.REJECTED and (
            type(row.returncode) is not int or row.returncode <= 0 or not row.complete
        ):
            return _invalid(facts)
        if row.stage is Stage.NOT_RUN and (row.returncode is not None or row.complete):
            return _invalid(facts)
    if not facts.comparison_requested and facts.comparison is not Stage.NOT_RUN:
        return _invalid(facts)
    proof_stages = (
        facts.strict_axiom_audit,
        *(row.stage for row in facts.checkers),
    )
    if facts.export_only:
        if (
            facts.build is not Stage.NOT_RUN
            or facts.coverage is not Stage.NOT_RUN
            or facts.comparison_requested
        ):
            return _invalid(facts)
        verification_stages = proof_stages
    else:
        verification_stages = (facts.build, facts.coverage, *proof_stages)
        downstream = (
            *proof_stages,
            *((facts.comparison,) if facts.comparison_requested else ()),
        )
        if facts.build is not Stage.PASS and facts.coverage in (Stage.PASS, Stage.REJECTED):
            return _invalid(facts)
        if (facts.build is not Stage.PASS or facts.coverage is not Stage.PASS) and any(
            stage in (Stage.PASS, Stage.REJECTED) for stage in downstream
        ):
            return _invalid(facts)

    comparison = (
        Comparison.NOT_REQUESTED
        if not facts.comparison_requested
        else Comparison.PASS
        if facts.comparison is Stage.PASS
        else Comparison.FAIL
        if facts.comparison is Stage.REJECTED
        else Comparison.INCOMPLETE
    )
    rejected = Stage.REJECTED in verification_stages
    passed = (
        all(stage is Stage.PASS for stage in verification_stages)
        and all_six_succeeded(
            tuple((row.name, row.returncode, row.complete) for row in facts.checkers)
        )
        and facts.evidence_complete
    )
    verification = Verdict.FAIL if rejected else Verdict.PASS if passed else Verdict.INCOMPLETE

    if not facts.evidence_complete:
        return Outcome(
            verification, comparison, facts.cleanup, Verdict.INCOMPLETE, "EVIDENCE_INCOMPLETE"
        )
    if not facts.custody_confirmed:
        return Outcome(
            verification, comparison, facts.cleanup, Verdict.INCOMPLETE, "CUSTODY_UNCONFIRMED"
        )
    if facts.cleanup is Cleanup.UNKNOWN:
        return Outcome(
            verification, comparison, facts.cleanup, Verdict.INCOMPLETE, "CLEANUP_UNKNOWN"
        )
    operation_stages = (
        *verification_stages,
        *((facts.comparison,) if facts.comparison_requested else ()),
    )
    if any(stage in _OPERATIONAL for stage in operation_stages):
        return Outcome(
            verification, comparison, facts.cleanup, Verdict.INCOMPLETE, "STAGE_INCOMPLETE"
        )
    if rejected:
        return Outcome(verification, comparison, facts.cleanup, Verdict.FAIL, "CONFIRMED_REJECTION")
    if not passed:
        return Outcome(verification, comparison, facts.cleanup, Verdict.INCOMPLETE, "STAGE_NOT_RUN")
    if facts.comparison_requested and facts.comparison is Stage.REJECTED:
        return Outcome(verification, comparison, facts.cleanup, Verdict.FAIL, "CONFIRMED_REJECTION")
    if facts.comparison_requested and facts.comparison is not Stage.PASS:
        return Outcome(verification, comparison, facts.cleanup, Verdict.INCOMPLETE, "STAGE_NOT_RUN")
    return Outcome(verification, comparison, facts.cleanup, Verdict.PASS, "COMPLETE")
