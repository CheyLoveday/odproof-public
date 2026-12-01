"""Protected complete-coverage reconciliation over actual exported artifacts."""

from __future__ import annotations

import json
import sys
from pathlib import Path

from formal_code.claim_json import ClaimError
from formal_code.coverage import bind_export, project_ownership, reconcile


def _raw(name: str) -> bytes:
    return (Path("/inputs") / name).read_bytes()


def main() -> int:
    try:
        scope = json.loads(_raw("scope.json"))
        required = {
            "targets",
            "protected_definitions",
            "dependency_protected_definitions",
            "candidate_sources",
            "reference_sources",
            "candidate_export_sha256",
            "reference_export_sha256",
            "max_bytes",
        }
        if type(scope) is not dict:
            raise ValueError("Closed independently selected coverage scope required")
        if set(scope) == required | {"selected_modules"}:
            candidate_modules = None
            reference_modules = tuple(scope["selected_modules"])
        elif set(scope) == required | {"candidate_modules", "reference_modules"}:
            if (
                type(scope["candidate_modules"]) is not list
                or type(scope["reference_modules"]) is not list
            ):
                raise ValueError("Independent coverage requires both source module lists")
            candidate_modules = tuple(scope["candidate_modules"])
            reference_modules = tuple(scope["reference_modules"])
        else:
            raise ValueError("Closed independently selected coverage scope required")
        reference = _raw("reference-inventory.json")
        candidate = _raw("candidate-inventory.json")
        exported = _raw("export-inventory.json")
        targets = tuple(scope["targets"])
        protected = tuple(scope["protected_definitions"])
        dependency = tuple(scope["dependency_protected_definitions"])
        result = reconcile(
            candidate,
            exported,
            reference_modules if candidate_modules is None else candidate_modules,
            allow_import_only=True,
            max_bytes=scope["max_bytes"],
        )
        ownership = project_ownership(
            reference,
            candidate,
            reference_modules,
            targets,
            protected,
            dependency,
            candidate_modules=candidate_modules,
            max_bytes=scope["max_bytes"],
        )
        candidate_export = bind_export(
            scope["candidate_sources"],
            scope["candidate_sources"],
            _raw("export.ndjson"),
            scope["candidate_export_sha256"],
        )
        reference_export = bind_export(
            scope["reference_sources"],
            scope["reference_sources"],
            _raw("reference.ndjson"),
            scope["reference_export_sha256"],
        )
        # Ownership binds both complete producer graphs to the independently
        # reviewed project surface. Candidate proof edges may legitimately
        # differ; every actual candidate edge must match its parsed export.
        # Protected types/bodies are compared separately by the Lean judge.
        complete = result.matches
        document = {
            "kind": "NATIVE_COVERAGE_V1",
            "matches": complete,
            "missing": list(result.missing),
            "extra": list(result.extra),
            "conflicting": list(result.conflicting),
            "project_declarations": len(ownership),
            "candidate_export_sha256": candidate_export,
            "reference_export_sha256": reference_export,
        }
        if candidate_modules is not None:
            reference_result = reconcile(
                reference,
                _raw("reference-export-inventory.json"),
                reference_modules,
                allow_import_only=True,
                max_bytes=scope["max_bytes"],
            )
            complete = complete and reference_result.matches
            document.update(
                kind="NATIVE_COVERAGE_V2",
                matches=complete,
                reference={
                    "matches": reference_result.matches,
                    "missing": list(reference_result.missing),
                    "extra": list(reference_result.extra),
                    "conflicting": list(reference_result.conflicting),
                },
            )
        Path("/work/coverage.json").write_text(
            json.dumps(document, sort_keys=True, separators=(",", ":")) + "\n", encoding="utf-8"
        )
        if not result.matches:
            return 3
        return 0 if complete else 2
    except (ClaimError, KeyError, TypeError, ValueError, OSError) as error:
        print(f"coverage evidence invalid: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
