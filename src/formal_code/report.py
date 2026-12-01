"""Final run reports built from validated results and explicitly supplied paper coverage."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

from formal_code.planning import read_object
from formal_code.verify import RequestError


def read_paper_coverage(path: Path) -> dict[str, Any]:
    notes = read_object(path)
    if (
        set(notes) != {"paper", "source_archive_sha256", "gaps"}
        or type(notes["paper"]) is not str
        or not notes["paper"].strip()
        or type(notes["source_archive_sha256"]) is not str
        or re.fullmatch(r"[0-9a-f]{64}", notes["source_archive_sha256"]) is None
        or type(notes["gaps"]) is not list
        or any(type(gap) is not str or not gap.strip() for gap in notes["gaps"])
    ):
        raise RequestError("Paper coverage requires a paper name, source archive SHA-256 and gaps")
    return notes


def paper_coverage(
    selection: dict[str, Any],
    *,
    source_digest: str | None = None,
    source_files: list[dict[str, Any]] | None = None,
    claim_plan: dict[str, Any] | None = None,
) -> dict[str, Any]:
    if claim_plan is not None:
        selection = claim_plan
    return {
        "source_archive_sha256": source_digest,
        "candidate_lean_source_files": (
            sum(row["path"].endswith(".lean") for row in source_files)
            if source_files is not None
            else None
        ),
        "selected_theorem_statements": selection.get("targets", []),
        "protected_definitions": selection.get("protected_definitions", []),
        "dependency_protected_definitions": selection.get("dependency_protected_definitions", []),
        "gaps": (
            [row["reason"] for row in claim_plan["obligations"] if row["kind"] == "unformalized"]
            if claim_plan is not None
            else None
        ),
    }


def run_report(summary: dict[str, Any], coverage: dict[str, Any] | None) -> dict[str, Any]:
    hosted = summary["operation"] == "modal-verify"
    native = (summary["native"] or {}) if hosted else summary
    focus = summary.get("focused") or {}
    scope = summary.get("scope")
    claim = native.get("claim_disposition")
    reason = native.get("reason")
    claim_incomplete = reason in {"CLAIM_READBACK_INCOMPLETE", "CLAIM_PUBLICATION_INCOMPLETE"}
    claim_requested = (
        claim is not None
        or claim_incomplete
        or (coverage is not None and coverage["gaps"] is not None)
    )
    assurance_status = "NOT_REQUESTED"
    assurance_scope = "NOT_REQUESTED"
    if claim_requested:
        assurance_scope = "CLAIM_CLOSURE"
        assurance_status = (
            "COMPLETE"
            if claim in {"MET", "NOT_MET"}
            and not claim_incomplete
            and (not hosted or summary["remote_validation"] == "VERIFIED")
            else "INCOMPLETE"
        )
    elif hosted and scope != "FOCUSED_CHECKS" and coverage is None:
        assurance_scope = "UNAVAILABLE"
        assurance_status = "INCOMPLETE"
    if scope == "FOCUSED_CHECKS":
        verification = {0: "PASS", 1: "FAIL"}.get(focus.get("exit_code", 3), "INCOMPLETE")
        comparison = "NOT_REQUESTED"
        finished = (
            verification in {"PASS", "FAIL"}
            and focus.get("cleanup") == "CONFIRMED"
            and all(row["status"] in {"PASS", "FAIL", "BLOCKED"} for row in focus["checks"])
        )
    else:
        comparison = native.get("comparison", "INCOMPLETE")
        proof = native.get("verification")
        verification = "INCOMPLETE"
        if proof == "FAIL" or comparison == "FAIL" or claim == "NOT_MET":
            verification = "FAIL"
        elif (
            proof == "PASS"
            and comparison in {"PASS", "NOT_REQUESTED"}
            and (not claim_requested or claim == "MET" and assurance_status == "COMPLETE")
        ):
            verification = "PASS"
        finished = native.get("overall") in {"PASS", "FAIL"}
        scope = "FROZEN_EXPORT" if scope == "EXPORT_VERIFIED" else "LEAN_PROJECT"
    if hosted and summary["remote_validation"] != "VERIFIED" and verification == "PASS":
        verification = "INCOMPLETE"
    complete = (
        finished
        and summary["exit_code"] in {0, 1}
        and (not hosted or summary["hosting_status"] == "COMPLETE")
    )
    return {
        "run_completion": "COMPLETE" if complete else "INCOMPLETE",
        "verification_verdict": verification,
        "assurance_status": assurance_status,
        "assurance_scope": assurance_scope,
        "paper_coverage": {
            "scope": scope,
            "selection_status": "AVAILABLE" if coverage is not None else "UNAVAILABLE",
            **(coverage if coverage is not None else paper_coverage({})),
            "statement_comparison": comparison,
            "notes_status": "NOT_SUPPLIED",
        },
    }


def include_paper_notes(summary: dict[str, Any], notes: dict[str, Any] | None) -> None:
    if notes is None or "paper_coverage" not in summary:
        return
    coverage = summary["paper_coverage"]
    if coverage["source_archive_sha256"] != notes["source_archive_sha256"]:
        coverage["notes_status"] = "SOURCE_MISMATCH"
        return
    coverage["notes_status"] = "SOURCE_MATCHED"
    coverage["paper"] = notes["paper"]
    coverage["gaps"] = list(dict.fromkeys([*(coverage["gaps"] or []), *notes["gaps"]]))
