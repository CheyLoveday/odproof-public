"""Pure claim reconciliation over explicitly authenticated, immutable observations.

Constructors validate bytes, never their provenance. Only the trusted evidence
shell supplies production facts; reviews remain attributed human judgments.
"""

from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from typing import Any, cast

from formal_code import claim_json as canonical
from formal_code.claim_contracts import names
from formal_code.claim_json import ClaimError


def require(condition: object, message: str) -> None:
    if not condition:
        raise ClaimError("CLAIM_INVALID", message)


def digest_body(value: dict[str, Any], field: str) -> str:
    return canonical.digest({k: v for k, v in value.items() if k != field})


def indexed(rows: list[dict[str, Any]], key: str) -> dict[str, dict[str, Any]]:
    result = {row[key]: row for row in rows}
    require(len(result) == len(rows), "Duplicate claim, obligation, artifact or record ID")
    return result


def scalar_value(value: dict[str, Any]) -> bool | Fraction:
    """Exact tagged data; Python's Boolean/integer equality is never a binding."""
    require(type(value) is dict, "Closed tagged literal object required")
    kind = value.get("kind")
    require(type(kind) is str, "A literal kind must be an exact string")
    if kind == "boolean":
        require(
            set(value) == {"kind", "value"} and type(value["value"]) is bool, "Boolean required"
        )
        return cast(bool, value["value"])
    if kind in {"natural", "integer"}:
        require(set(value) == {"kind", "value"} and type(value["value"]) is int, "Integer required")
        require(-(2**63) <= value["value"] < 2**63, "Unsupported integer magnitude")
        require(kind != "natural" or value["value"] >= 0, "Negative natural")
        return Fraction(value["value"])
    require(
        kind == "rational" and set(value) == {"kind", "numerator", "denominator"},
        "Unsupported literal codec",
    )
    n, d = value["numerator"], value["denominator"]
    require(
        type(n) is int and type(d) is int and -(2**63) <= n < 2**63 and 0 < d < 2**63,
        "Bounded rational required",
    )
    result = Fraction(n, d)
    require(
        result.numerator == n and result.denominator == d,
        "Rational must be reduced, with canonical zero",
    )
    return result


def validate_data(value: dict[str, Any]) -> None:
    require(type(value) is dict, "Closed typed value required")
    if value.get("kind") == "sequence":
        require(
            set(value) == {"kind", "items"}
            and type(value["items"]) is list
            and len(value["items"]) <= 512,
            "Bounded finite scalar sequence required",
        )
        for item in value["items"]:
            scalar_value(item)
    else:
        scalar_value(value)


def validate_literal(value: dict[str, Any]) -> None:
    require(type(value) is dict, "Closed typed literal required")
    if value.get("kind") != "records":
        validate_data(value)
        return
    require(
        set(value) == {"kind", "records"}
        and type(value["records"]) is list
        and len(value["records"]) <= 512,
        "Bounded closed records literal required",
    )
    for row in value["records"]:
        require(
            type(row) is dict
            and set(row) == {"record_id", "value"}
            and type(row["record_id"]) is str
            and 0 < len(row["record_id"].encode()) <= 128,
            "Closed record identity required",
        )
        validate_data(row["value"])


def equal_data(a: dict[str, Any], b: dict[str, Any]) -> bool:
    validate_data(a)
    validate_data(b)
    if a["kind"] == "sequence" or b["kind"] == "sequence":
        return (
            a["kind"] == b["kind"]
            and len(a["items"]) == len(b["items"])
            and all(equal_data(x, y) for x, y in zip(a["items"], b["items"], strict=True))
        )
    return type(scalar_value(a)) is type(scalar_value(b)) and scalar_value(a) == scalar_value(b)


def equal_records(a: list[bytes], b: list[bytes], semantics: str) -> bool:
    """The explicit sequence/multiplicity reconciliation boundary."""
    return a == b if semantics == "sequence" else sorted(a) == sorted(b)


def proof_covered(endpoint: str, endpoints: set[str]) -> bool:
    """A required terminal name must be in authenticated checked coverage."""
    return endpoint in endpoints


def term_for_value(value: dict[str, Any]) -> dict[str, Any]:
    if value["kind"] == "rational":
        return {
            "kind": "rational_ref",
            "numerator": value["numerator"],
            "denominator": value["denominator"],
        }
    return {"kind": "declaration", "name": value["numerator"]}


def validate_endpoint_observation(value: dict[str, Any]) -> None:
    require(
        type(value) is dict and set(value) == {"form", "function", "arguments", "result"},
        "Closed endpoint observation required",
    )
    require(
        type(value["form"]) is str and value["form"] in {"equality", "application"},
        "Unknown endpoint observation form",
    )
    names([value["function"]])
    require(
        type(value["arguments"]) is list and len(value["arguments"]) <= 512,
        "Bounded endpoint arguments required",
    )
    for arg in value["arguments"]:
        require(type(arg) is dict, "Closed endpoint argument required")
        if arg.get("kind") == "declaration":
            require(set(arg) == {"kind", "name"}, "Closed declaration argument required")
            names([arg["name"]])
        elif arg.get("kind") == "rational_ref":
            require(
                set(arg) == {"kind", "numerator", "denominator"}, "Closed pair argument required"
            )
            names([arg["numerator"]])
            names([arg["denominator"]])
        else:
            scalar_value(arg)
    if value["form"] == "equality":
        require(
            type(value["result"]) is dict and set(value["result"]) == {"numerator", "denominator"},
            "Equality literal references required",
        )
        names([value["result"]["numerator"]])
        if value["result"]["denominator"] is not None:
            names([value["result"]["denominator"]])
    else:
        require(value["result"] is None, "Predicate application cannot invent a result")


def check_endpoint_binding(
    endpoint: str,
    point: dict[str, Any],
    observed: dict[str, Any],
    observations: dict[str, dict[str, Any]],
    endpoints: set[str],
    *,
    form: str = "equality",
    instance_argument: int | None = None,
) -> None:
    require(
        endpoint in endpoints and endpoint in observations,
        "Checked typed endpoint binding unavailable",
    )
    actual = observations[endpoint]
    require(
        actual["form"] == form
        and actual["function"] == point["function"]
        and canonical.dumps(actual["arguments"]) == canonical.dumps(point["arguments"]),
        "Endpoint does not bind the selected function/predicate and exact arguments",
    )
    if form == "equality":
        require(
            canonical.dumps(actual["result"])
            == canonical.dumps(
                {"numerator": observed["numerator"], "denominator": observed["denominator"]}
            ),
            "Equality endpoint does not bind the selected protected value",
        )
    else:
        require(
            type(instance_argument) is int and 0 <= instance_argument < len(point["arguments"]),
            "Application instance position missing",
        )
        require(
            canonical.dumps(point["arguments"][instance_argument])
            == canonical.dumps(term_for_value(observed)),
            "Application endpoint belongs to another input instance",
        )


def check_output_budget(plan: dict[str, Any], obligations: dict[str, dict[str, Any]]) -> None:
    """Account the actual expanded closure structure before any provider effect."""
    maximum_scalar = {"kind": "rational", "numerator": -(2**63), "denominator": 2**63 - 1}
    evidence = [f"{n:064x}" for n in range(len(plan["artifacts"]) + 2)]
    findings = [
        {
            "obligation_id": o["obligation_id"],
            "status": "INCOMPLETE",
            "evidence_kind": "external_assumption",
            # This V3 reason is selected text, so JSON escaping can make its
            # encoded size much larger than its UTF-8 input size. Model the
            # exact direct output; it cannot have dependencies or propagate
            # a different explanation. Other variants keep the prior bound.
            "reason": "No reviewed formal interface: " + o["reason"]
            if o["kind"] == "unformalized"
            else "x" * 4096,
            "artifact_digests": evidence,
            "values": [maximum_scalar, maximum_scalar]
            if o["kind"] in {"witness", "transport", "report"}
            else [],
        }
        for o in plan["obligations"]
    ]
    claims = [
        {
            "claim_id": c["claim_id"],
            "status": "INCOMPLETE",
            "obligations": sorted(reachable(c["obligations"], obligations)),
            "residual_assumptions": c["premises"],
        }
        for c in plan["claims"]
    ]
    template = {
        "schema_version": "ClaimAssuranceV1",
        "plan_digest": "f" * 64,
        "attempt_id": "x" * 64,
        "collection_digest": "f" * 64,
        "assessment_implementation_digest": "f" * 64,
        "bindings": plan["bindings"],
        "disposition": "INCOMPLETE",
        "claims": claims,
        "findings": findings,
        "historical_evidence": [f"{n:064x}" for n in range(1024)],
        "operational_complete": False,
        "assurance_status": "INCOMPLETE",
        "consumer_acceptance": "NOT_ASSERTED",
        "sidecar_digest": "f" * 64,
    }
    raw = canonical.dumps(template)  # Also enforces canonical aggregate node/depth limits.
    require(
        len(raw) <= plan["limits"]["sidecar_bytes"],
        "Selected sidecar reader/output allowance cannot cover expanded claim closures",
    )
    # The ordinary report also retains the closed assessment beside the legacy
    # claims/findings fields. Shared Python references are encoded twice. Leave
    # 1,024 nodes for the bounded error/provenance envelope; bulky original-run
    # metadata can still require the explicit compact output-failure report.
    canonical.dumps(
        {
            "claim_assurance": {"assessment": template, "claims": claims, "findings": findings},
            "output_envelope_reserve": [None] * 1024,
        }
    )


def literal(value: bool | Fraction) -> dict[str, Any]:
    if type(value) is bool:
        return {"kind": "boolean", "value": value}
    require(
        -(2**63) <= value.numerator < 2**63 and value.denominator < 2**63,
        "Derived value exceeds supported wire magnitude",
    )
    return {"kind": "rational", "numerator": value.numerator, "denominator": value.denominator}


def numeric(value: dict[str, Any]) -> Fraction:
    result = scalar_value(value)
    require(type(result) is Fraction, "Numeric value required, never a Boolean")
    return cast(Fraction, result)


def references(value: object) -> set[str]:
    """Only the closed value-reference shape carries read-back declarations."""
    if type(value) is dict:
        row = cast(dict[str, Any], value)
        if (
            set(row) == {"kind", "numerator", "denominator"}
            and row["kind"]
            in {"boolean", "natural", "integer", "rational", "sequence", "records", "rational_ref"}
            and type(row["numerator"]) is str
        ):
            return {row["numerator"]} | ({row["denominator"]} if row["denominator"] else set())
        if set(row) == {"kind", "name"} and row["kind"] == "declaration":
            return {row["name"]}
        selected = {row["function"]} if set(row) == {"function", "arguments"} else set()
        if set(row) == {"kind", "endpoint", "predicate", "quantity", "input"}:
            selected |= {row["predicate"], row["quantity"]}
        return selected | set().union(*(references(child) for child in row.values()))
    if type(value) is list:
        return set().union(*(references(child) for child in value))
    return set()


def certificate_endpoints(
    roles: dict[str, str], obligations: dict[str, dict[str, Any]]
) -> tuple[str, ...]:
    return tuple(
        obligations[roles[role]]["endpoint"]
        for role in ("soundness", "validity", "acceptance", "application")
    )


def reachable(roots: list[str], obligations: dict[str, dict[str, Any]]) -> set[str]:
    pending, seen = list(roots), set()
    while pending:
        name = pending.pop()
        require(name in obligations, "Missing obligation reference")
        if name not in seen:
            seen.add(name)
            pending.extend(obligations[name]["depends_on"])
    return seen


def validate_plan_content(plan: dict[str, Any], *, strict_claim_inputs: bool = True) -> None:
    """Semantic checks after the existing closed schema has checked every field."""
    require(digest_body(plan, "plan_digest") == plan["plan_digest"], "Claim-plan digest differs")
    limits = plan["limits"]
    require(
        len(canonical.dumps(plan)) <= limits["plan_bytes"], "Plan exceeds selected byte allowance"
    )
    obligations = indexed(plan["obligations"], "obligation_id")
    indexed(plan["claims"], "claim_id")
    artifacts = indexed(plan["artifacts"], "artifact_id")
    require(
        len(obligations) <= limits["obligations"] and len(plan["claims"]) <= limits["claims"],
        "Plan exceeds selected inventory allowance",
    )
    require(
        sum(len(o["depends_on"]) for o in obligations.values()) <= limits["edges"],
        "Plan exceeds selected edge allowance",
    )
    require(
        limits["sidecar_bytes"] <= limits["retained_bytes"], "Sidecar/retention capacity conflict"
    )
    require(
        limits["artifact_bytes"] <= limits["artifact_aggregate_bytes"],
        "Reader/aggregate capacity conflict",
    )
    for key in ("targets", "protected_definitions", "dependency_protected_definitions"):
        names(plan[key], empty=True)
    require(
        references(plan["obligations"]) <= set(plan["protected_definitions"]),
        "Every typed read-back definition must be project-protected; dependency-only read-back is unsupported",
    )
    families = {
        "proof": "C03",
        "review": "C01",
        "assumption": "C01",
        "witness": "C02",
        "transport": "C04",
        "membership": "C04",
        "report": "C05",
        "unformalized": "C03",
    }
    for obligation in obligations.values():
        require(
            obligation["family"] == families[obligation["kind"]], "Obligation family/kind conflict"
        )
        reachable(obligation["depends_on"], obligations)
        if obligation["kind"] == "review":
            require(
                not obligation["depends_on"],
                "An attributed review cannot bootstrap dependent evidence",
            )
        if obligation["kind"] == "unformalized":
            require(
                not obligation["depends_on"], "Unformalized obligation cannot depend on evidence"
            )
        if obligation["kind"] in {"proof", "witness"}:
            names([obligation["endpoint"]])
        if obligation["kind"] == "witness":
            review = obligations.get(obligation["oracle_review"], {})
            require(
                review.get("kind") == "review"
                and review["review"]["role"] == "oracle"
                and obligation["oracle_review"] in obligation["depends_on"],
                "Independent oracle review must be an explicit prerequisite",
            )
            validate_data(obligation["expected"])
        if obligation["kind"] in {"transport", "membership"}:
            require(obligation["artifact_id"] in artifacts, "Missing input artifact")
        if obligation["kind"] == "membership":
            require(
                obligation["observed_records"]["kind"] == "records"
                and obligation["observed_records"]["denominator"] is None,
                "Membership needs a complete observed records literal",
            )
            names([obligation["observation"]["endpoint"]])
            require(
                artifacts[obligation["artifact_id"]]["channel"] == "reviewed",
                "Expected universe must use the reviewed channel",
            )
            require(
                len(obligation["applications"]) <= limits["records"],
                "Application inventory exceeds selected allowance",
            )
            for app in obligation["applications"]:
                if app["endpoint"]:
                    names([app["endpoint"]])
                if app["binding"] is not None:
                    b = app["binding"]
                    require(
                        (b["form"] == "equality" and b["instance_argument"] is None)
                        or (
                            b["form"] == "application"
                            and type(b["instance_argument"]) is int
                            and b["instance_argument"] < len(b["point"]["arguments"])
                            and canonical.dumps(b["point"]["arguments"][b["instance_argument"]])
                            == canonical.dumps(term_for_value(app["value"]))
                        ),
                        "Application must identify its exact typed instance argument",
                    )
                if app["disposition"] == "admitted":
                    require(
                        app["endpoint"] is not None
                        and app["binding"] is not None
                        and app["exclusion_review"] is None,
                        "Admitted application needs its checked endpoint",
                    )
                elif app["disposition"] == "excluded":
                    review = obligations.get(app["exclusion_review"], {})
                    require(
                        review.get("kind") == "review"
                        and review["review"]["role"] == "exclusion"
                        and app["exclusion_review"] in obligation["depends_on"],
                        "Exclusion requires an attributed reviewed policy",
                    )
                else:
                    require(
                        app["exclusion_review"] is None,
                        "Unresolved input cannot carry an exclusion",
                    )
        if obligation["kind"] == "report":
            for item in obligation["display"]:
                scalar_value(item)
            op, inputs = obligation["operation"], obligation["inputs"]
            if plan["schema_version"] in {"ClaimPlanV2", "ClaimPlanV3"}:
                support = obligation["support"]
                require(
                    (op in {"count", "sum"} and support is None)
                    or (
                        op in {"scalar", "interval", "decision"}
                        and support is not None
                        and support["kind"] == ("equality" if op == "scalar" else "enclosure")
                    ),
                    "V2 scalar/enclosure reports require exact checked relation support",
                )
                if support is not None:
                    require(
                        any(
                            obligations[n]["kind"] == "proof"
                            and obligations[n]["endpoint"] == support["endpoint"]
                            for n in reachable(obligation["depends_on"], obligations)
                        ),
                        "Report relation must be an explicit prerequisite proof",
                    )
            require(
                (op != "scalar" or len(inputs) == 1)
                and (op not in {"interval", "decision"} or len(inputs) == 2),
                "Report input arity differs",
            )
            require(
                len(obligation["input_bindings"]) == len(inputs),
                "Every reported input needs a checked function/input/value equality",
            )
            require(
                all(ref["kind"] not in {"sequence", "records"} for ref in inputs),
                "Scalar report requires scalar inputs",
            )
            require(
                op in {"count", "sum"} or obligation["membership"] is None,
                "Only counts/sums use a membership reference",
            )
            if obligation["membership"] is not None:
                member = obligations.get(obligation["membership"], {})
                require(
                    member.get("kind") == "membership"
                    and obligation["membership"] in obligation["depends_on"]
                    and not inputs,
                    "Batch aggregate must derive inputs from its declared membership",
                )
            else:
                require(
                    op != "count" and obligation["partition"] == "all",
                    "Count requires membership; detached scalar lists cannot select a batch partition",
                )
            if op == "decision":
                require(
                    obligation["threshold"] is not None and obligation["relation"] is not None,
                    "Decision requires a threshold and exact inequality",
                )
                numeric(obligation["threshold"])
            else:
                require(
                    obligation["threshold"] is None and obligation["relation"] is None,
                    "Unexpected decision fields",
                )
            require(
                len(obligation["display"]) in {0, 2 if op == "interval" else 1},
                "Report display arity differs",
            )
    group_members: set[str] = set()
    for group in plan["joint_proofs"]:
        names([group["endpoint"]])
        require(not group_members.intersection(group["members"]), "Overlapping joint discharges")
        group_members.update(group["members"])
        require(
            all(obligations.get(n, {}).get("kind") == "proof" for n in group["members"]),
            "Joint proof can discharge only declared proof obligations",
        )
    all_selected: set[str] = set()
    unformalized_owners: set[str] = set()
    for claim in plan["claims"]:
        selected = reachable(claim["obligations"], obligations)
        all_selected |= selected
        require(
            any(
                obligations[n]["kind"] == "review"
                and obligations[n]["review"]["role"] == "correspondence"
                for n in selected
            ),
            "Each claim requires attributed interface correspondence review",
        )
        endpoints = {
            obligations[n]["endpoint"] for n in selected if obligations[n]["kind"] == "proof"
        }
        unresolved = {n for n in selected if obligations[n]["kind"] == "unformalized"}
        if plan["schema_version"] == "ClaimPlanV3" and claim["formal_interface"] == "not_reviewed":
            require(
                not claim["required_endpoints"]
                and claim["certificate"] is None
                and bool(unresolved),
                "Missing reviewed interface requires an unresolved formalization obligation and no endpoint",
            )
            require(
                not unformalized_owners.intersection(unresolved),
                "Unresolved obligation must belong to one claim",
            )
            unformalized_owners |= unresolved
        else:
            require(not unresolved, "Reviewed interface cannot use an unformalized obligation")
            require(
                bool(claim["required_endpoints"]) and set(claim["required_endpoints"]) <= endpoints,
                "Required claim endpoints need explicit proof obligations",
            )
        if claim["certificate"] is not None:
            roles = list(claim["certificate"].values())
            require(
                len(set(roles)) == 4
                and set(roles) <= selected
                and all(obligations[n]["kind"] == "proof" for n in roles),
                "Certificate soundness, validity, actual acceptance and application need separate required proof obligations",
            )
            if strict_claim_inputs:
                require(
                    len({obligations[n]["endpoint"] for n in roles}) == 4,
                    "Certificate roles must select distinct proof endpoints",
                )
            require(
                obligations[claim["certificate"]["application"]]["endpoint"]
                in claim["required_endpoints"],
                "Certificate application must be a required terminal endpoint",
            )
        for name in selected:
            o = obligations[name]
            assumptions = (
                o["residual_assumptions"]
                if o["kind"] == "proof"
                else [o["premise"]]
                if o["kind"] == "assumption"
                else []
            )
            require(
                set(assumptions) <= set(claim["premises"]),
                "An unconditional claim cannot absorb residual assumptions",
            )
        if claim["kind"] == "batch_report":
            require(
                any(obligations[n]["kind"] == "membership" for n in selected)
                and any(obligations[n]["kind"] == "report" for n in selected),
                "Batch claim needs membership and reporting obligations",
            )
            require(
                all(
                    obligations[n]["operation"] not in {"sum", "count"}
                    or obligations[n]["membership"] is not None
                    for n in selected
                    if obligations[n]["kind"] == "report"
                ),
                "A batch sum/count must bind its reviewed membership",
            )
    require(all_selected == set(obligations), "Unselected obligations would hide their disposition")
    check_output_budget(plan, obligations)


def validate_assurance_content(value: dict[str, Any]) -> None:
    require(
        digest_body(value, "sidecar_digest") == value["sidecar_digest"],
        "Claim sidecar digest differs",
    )
    findings = indexed(value["findings"], "obligation_id")
    indexed(value["claims"], "claim_id")
    for claim in value["claims"]:
        require(set(claim["obligations"]) <= findings.keys(), "Claim finding missing")
        require(
            claim["status"] == disposition([findings[n]["status"] for n in claim["obligations"]]),
            "Claim disposition differs from findings",
        )
    expected = disposition([c["status"] for c in value["claims"]])
    if expected == "MET" and not value["operational_complete"]:
        expected = "INCOMPLETE"
    require(value["disposition"] == expected, "Claim/operational disposition differs")
    require(
        expected != "MET" or value["collection_digest"] is not None,
        "Complete claim needs verified collection evidence",
    )


@dataclass(frozen=True, slots=True)
class ValidatedClaimPlan:
    canonical_bytes: bytes
    strict_claim_inputs: bool = True

    def __post_init__(self) -> None:
        from formal_code.claim_contracts import MAX_RESULT_BYTES, validate_document

        parsed = validate_document(
            canonical.loads(self.canonical_bytes, max_bytes=MAX_RESULT_BYTES),
            strict_claim_inputs=self.strict_claim_inputs,
        )
        require(
            parsed["schema_version"] in {"ClaimPlanV1", "ClaimPlanV2", "ClaimPlanV3"},
            "A versioned reviewed claim plan is required",
        )

    def to_dict(self) -> dict[str, Any]:
        return cast(dict[str, Any], canonical.loads(self.canonical_bytes))


def validate_claim_plan(value: object, *, strict_claim_inputs: bool = True) -> ValidatedClaimPlan:
    return ValidatedClaimPlan(canonical.dumps(value), strict_claim_inputs=strict_claim_inputs)


@dataclass(frozen=True, slots=True)
class VerifiedClaimFacts:
    """Trusted shell API. Instantiating this type does not authenticate observations."""

    bindings: bytes
    endpoints: tuple[str, ...] = ()
    literals: tuple[tuple[str, bytes], ...] = ()
    artifacts: tuple[tuple[str, bytes], ...] = ()
    evidence_digests: tuple[str, ...] = ()
    attempt_id: str = "unexecuted"
    collection_digest: str | None = None
    implementation_digest: str = "0" * 64
    operational_complete: bool = False
    provenance: str = "supplied-unverified"
    historical_evidence: tuple[str, ...] = ()
    endpoint_observations: tuple[tuple[str, bytes], ...] = ()
    false_boolean_equalities: tuple[str, ...] = ()
    certificate_joins: tuple[tuple[str, ...], ...] | None = None

    def __post_init__(self) -> None:
        require(
            type(self.bindings) is bytes and len(self.bindings) <= 4096,
            "Immutable bounded claim bindings required",
        )
        canonical.loads(self.bindings)
        require(
            type(self.endpoints) is tuple and len(self.endpoints) <= 512,
            "Immutable bounded endpoint coverage required",
        )
        names(list(self.endpoints), empty=True)
        require(
            type(self.false_boolean_equalities) is tuple
            and len(self.false_boolean_equalities) <= len(self.endpoints)
            and set(names(list(self.false_boolean_equalities), empty=True)) <= set(self.endpoints),
            "Boolean equality observations must be covered endpoints",
        )
        if self.certificate_joins is not None:
            require(
                type(self.certificate_joins) is tuple
                and len(self.certificate_joins) <= 512
                and all(
                    type(row) is tuple
                    and len(row) == 4
                    and set(names(list(row))) <= set(self.endpoints)
                    for row in self.certificate_joins
                )
                and len(set(self.certificate_joins)) == len(self.certificate_joins),
                "Certificate joins must uniquely select four covered endpoints",
            )
        require(
            type(self.literals) is tuple and len(self.literals) <= 512,
            "Immutable bounded literal observations required",
        )
        require(
            type(self.artifacts) is tuple and len(self.artifacts) <= 128,
            "Immutable bounded artifacts required",
        )
        require(
            type(self.endpoint_observations) is tuple and len(self.endpoint_observations) <= 512,
            "Immutable bounded endpoint observations required",
        )
        for inventory in (self.literals, self.artifacts, self.endpoint_observations):
            require(
                all(
                    type(row) is tuple
                    and len(row) == 2
                    and type(row[0]) is str
                    and type(row[1]) is bytes
                    for row in inventory
                ),
                "Immutable observation pairs required",
            )
            require(
                len({row[0] for row in inventory}) == len(inventory),
                "Duplicate observation identity",
            )
        require(
            sum(len(raw) for _, raw in self.artifacts) <= 8 * 1024**2
            and all(len(raw) <= 1024**2 for _, raw in self.artifacts),
            "Artifact observation allowance exceeded",
        )
        for _, raw in self.literals:
            require(len(raw) <= 1024**2, "Literal observation allowance exceeded")
            value = canonical.loads(raw)
            require(type(value) is dict, "Closed literal required")
            validate_literal(cast(dict[str, Any], value))
        require(
            type(self.endpoint_observations) is tuple and len(self.endpoint_observations) <= 512,
            "Immutable bounded endpoint observations required",
        )
        require(
            sum(len(raw) for _, raw in self.literals) <= 8 * 1024**2,
            "Literal aggregate allowance exceeded",
        )
        require(
            sum(len(raw) for _, raw in self.endpoint_observations) <= 1024**2,
            "Endpoint binding aggregate allowance exceeded",
        )
        for _, raw in self.endpoint_observations:
            require(len(raw) <= 1024**2, "Endpoint observation allowance exceeded")
            validate_endpoint_observation(cast(dict[str, Any], canonical.loads(raw)))
        require(
            type(self.evidence_digests) is tuple and len(self.evidence_digests) <= 1024,
            "Immutable bounded evidence references required",
        )
        require(
            type(self.historical_evidence) is tuple and len(self.historical_evidence) <= 1024,
            "Immutable bounded historical references required",
        )
        digests = (
            *self.evidence_digests,
            *self.historical_evidence,
            self.implementation_digest,
            *((self.collection_digest,) if self.collection_digest is not None else ()),
        )
        require(
            all(
                type(d) is str and len(d) == 64 and set(d) <= set("0123456789abcdef")
                for d in digests
            ),
            "Full evidence identity required",
        )
        require(
            type(self.operational_complete) is bool, "Exact operational completion flag required"
        )
        require(
            type(self.provenance) is str
            and self.provenance
            in {
                "observed",
                "retained-qualified",
                "supplied-unverified",
                "planned",
                "experiment-only",
            },
            "Unknown evidence origin",
        )


def disposition(statuses: list[str]) -> str:
    return (
        "NOT_MET" if "NOT_MET" in statuses else "INCOMPLETE" if "INCOMPLETE" in statuses else "MET"
    )


def read_value(ref: dict[str, Any], values: dict[str, dict[str, Any]]) -> dict[str, Any]:
    require(ref["numerator"] in values, "Protected literal read-back missing or unsupported")
    source = values[ref["numerator"]]
    if ref["kind"] != "rational":
        require(
            ref["denominator"] is None and source["kind"] == ref["kind"],
            "Literal type differs from reviewed codec",
        )
        validate_literal(source)
        return dict(source)
    require(ref["denominator"] in values, "Rational denominator read-back missing")
    denominator = values[ref["denominator"]]
    require(
        source["kind"] in {"natural", "integer"} and denominator["kind"] == "natural",
        "Rational component types differ",
    )
    n, d = numeric(source), numeric(denominator)
    require(d > 0, "Rational denominator must be positive")
    return literal(n / d)


def decode_records(
    raw: bytes, units: str, limit: int, *, strict_claim_inputs: bool = True
) -> list[dict[str, Any]]:
    value = canonical.loads(raw)
    require(
        type(value) is dict and set(value) == {"units", "records"} and value["units"] == units,
        "Typed transport units or shape differ",
    )
    rows = cast(dict[str, Any], value)["records"]
    require(type(rows) is list and len(rows) <= limit, "Manifest record allowance exceeded")
    ids: set[str] = set()
    for row in rows:
        require(
            type(row) is dict and set(row) == {"record_id", "value"},
            "Closed manifest record required",
        )
        require(
            type(row["record_id"]) is str and 0 < len(row["record_id"].encode()) <= 128,
            "Bounded record ID required",
        )
        if strict_claim_inputs:
            record_id = row["record_id"]
            require(record_id not in ids, "Duplicate stable record ID in reviewed manifest")
            ids.add(record_id)
        validate_data(row["value"])
    return cast(list[dict[str, Any]], rows)


def report_values(
    o: dict[str, Any],
    values: dict[str, dict[str, Any]],
    obligations: dict[str, dict[str, Any]],
    observations: dict[str, dict[str, Any]],
    endpoints: set[str],
) -> tuple[str, str, list[dict[str, Any]]]:
    support = o.get("support")
    if support is not None:
        expected = {
            "form": "application",
            "function": support["predicate"],
            "arguments": [
                {"kind": "declaration", "name": support["quantity"]},
                support["input"],
                *(term_for_value(ref) for ref in o["inputs"]),
            ],
            "result": None,
        }
        require(
            support["endpoint"] in endpoints
            and support["endpoint"] in observations
            and canonical.dumps(observations[support["endpoint"]]) == canonical.dumps(expected),
            "Checked report relation does not bind the same quantity, input and exact values",
        )
    for ref, binding in zip(o["inputs"], o["input_bindings"], strict=True):
        check_endpoint_binding(binding["endpoint"], binding["point"], ref, observations, endpoints)
    inputs = [read_value(ref, values) for ref in o["inputs"]]
    if o["membership"] is not None:
        selected = obligations[o["membership"]]["applications"]
        selected = [
            a for a in selected if o["partition"] == "all" or a["disposition"] == o["partition"]
        ]
        inputs = [read_value(a["value"], values) for a in selected]
    operation = o["operation"]
    if operation == "scalar":
        scalar_value(inputs[0])
        outputs = inputs
    elif operation == "count":
        outputs = [literal(Fraction(len(inputs)))]
    elif operation == "sum":
        total = Fraction(0)
        for item in inputs:
            total += numeric(item)
            require(
                total.numerator.bit_length() <= 4096 and total.denominator.bit_length() <= 4096,
                "Aggregation arithmetic allowance exceeded",
            )
        outputs = [literal(total)]
    else:
        lower, upper = map(numeric, inputs)
        require(lower <= upper, "Reversed enclosure")
        if operation == "interval":
            outputs = [literal(lower), literal(upper)]
            if o["display"]:
                a, b = map(numeric, o["display"])
                if a > lower or b < upper or a > b:
                    return (
                        "NOT_MET",
                        "Displayed interval rounds inward or loses containment",
                        outputs,
                    )
            return "MET", "Outward interval and declared scope reconciled", outputs
        threshold = numeric(o["threshold"])
        if o["relation"] == "gt":
            decision = True if lower > threshold else False if upper <= threshold else None
        else:
            decision = True if lower >= threshold else False if upper < threshold else None
        if decision is None:
            return (
                "INCOMPLETE",
                "Enclosure crosses the decision boundary",
                [literal(lower), literal(upper)],
            )
        outputs = [literal(decision)]
    if o["display"] and any(
        canonical.dumps(a) != canonical.dumps(b) for a, b in zip(outputs, o["display"], strict=True)
    ):
        # Exact numeric values may have a different reviewed integer/rational tag.
        if any(
            type(scalar_value(a)) is not type(scalar_value(b)) or scalar_value(a) != scalar_value(b)
            for a, b in zip(outputs, o["display"], strict=True)
        ):
            return "NOT_MET", "Displayed value differs from supported exact derivation", outputs
    return "MET", "Exact selected report derivation reconciled", outputs


def reconcile_claim_evidence(
    plan: ValidatedClaimPlan, facts: VerifiedClaimFacts
) -> list[dict[str, Any]]:
    p = plan.to_dict()
    obligations = indexed(p["obligations"], "obligation_id")
    current = (
        facts.provenance in {"observed", "retained-qualified"}
        and facts.collection_digest is not None
        and facts.bindings == canonical.dumps(p["bindings"])
    )
    endpoints = set(facts.endpoints).intersection(p["targets"]) if current else set()
    certificate_acceptance = {
        claim["certificate"]["acceptance"]
        for claim in p["claims"]
        if claim["certificate"] is not None
    }
    missing_acceptance_binding = set()
    unjoined_applications = set()
    if current and facts.certificate_joins is not None:
        joins = set(facts.certificate_joins)
        for claim in p["claims"]:
            roles = claim["certificate"]
            if roles is None:
                continue
            acceptance = obligations[roles["acceptance"]]
            if not any(
                witness["kind"] == "witness"
                and witness["endpoint"] == acceptance["endpoint"]
                and witness["observed"]["kind"] == "boolean"
                and witness["expected"] == {"kind": "boolean", "value": True}
                for witness in (obligations[name] for name in acceptance["depends_on"])
            ):
                missing_acceptance_binding.add(roles["acceptance"])
            if certificate_endpoints(roles, obligations) not in joins:
                unjoined_applications.add(roles["application"])
    values = (
        {name: cast(dict[str, Any], canonical.loads(raw)) for name, raw in facts.literals}
        if current
        else {}
    )
    require(len(values) == len(facts.literals) or not current, "Conflicting literal read-back")
    observations = (
        {
            name: cast(dict[str, Any], canonical.loads(raw))
            for name, raw in facts.endpoint_observations
        }
        if current
        else {}
    )
    require(
        not current or len(facts.evidence_digests) <= len(p["artifacts"]) + 2,
        "Evidence exceeds predeclared sidecar budget",
    )
    artifacts = dict(facts.artifacts) if current else {}
    inputs = indexed(p["artifacts"], "artifact_id")
    direct: dict[str, dict[str, Any]] = {}
    kinds = {
        "proof": "formal_proof",
        "review": "attributed_review",
        "assumption": "external_assumption",
        "witness": "exact_witness",
        "transport": "audited_transport",
        "membership": "membership",
        "report": "report",
        "unformalized": "unresolved",
    }

    def records(artifact_id: str) -> list[dict[str, Any]]:
        spec = inputs[artifact_id]
        require(
            artifact_id in artifacts
            and sha256(artifacts[artifact_id]).hexdigest() == spec["sha256"],
            "Source artifact unavailable or changed",
        )
        return decode_records(
            artifacts[artifact_id],
            spec["units"],
            p["limits"]["records"],
            strict_claim_inputs=plan.strict_claim_inputs,
        )

    def reviewed(name: str) -> bool:
        o = obligations.get(name, {})
        if o.get("kind") != "review":
            return False
        r = o["review"]
        return r["outcome"] == "MET" and (
            r["role"] != "oracle"
            or r["independence_declared"]
            and not set(r["derivation_lineage"]).intersection(p["candidate_lineage"])
        )

    for name, o in obligations.items():
        status, reason, output = (
            "INCOMPLETE",
            "Verified current collection evidence unavailable",
            [],
        )
        if o["kind"] == "unformalized":
            reason = "No reviewed formal interface: " + o["reason"]
        elif current:
            try:
                kind = o["kind"]
                if kind == "proof":
                    status = "MET" if proof_covered(o["endpoint"], endpoints) else "INCOMPLETE"
                    reason = (
                        "Checked protected endpoint"
                        if status == "MET"
                        else "Required endpoint missing from verified protected declaration coverage"
                    )
                    if (
                        name in certificate_acceptance
                        and o["endpoint"] in facts.false_boolean_equalities
                    ):
                        status = "INCOMPLETE"
                        reason = "Selected certificate acceptance endpoint concludes a Boolean equality with false"
                    elif name in missing_acceptance_binding:
                        status = "INCOMPLETE"
                        reason = "Certificate acceptance requires a reviewed true-result witness for the exact checker and arguments"
                    elif name in unjoined_applications:
                        status = "INCOMPLETE"
                        reason = "Checked soundness, validity, acceptance and application do not join at the selected certificate instance"
                elif kind == "review":
                    status = o["review"]["outcome"]
                    if status == "MET" and not reviewed(name):
                        status = "INCOMPLETE"
                    reason = "Attributed review; declared scope, lineage and limitations retained"
                elif kind == "assumption":
                    status, reason = (
                        "MET",
                        "External assumption retained explicitly; not established as a fact",
                    )
                elif kind == "witness":
                    require(
                        o["endpoint"] in endpoints and reviewed(o["oracle_review"]),
                        "Checked observation endpoint and independently attributed oracle required",
                    )
                    check_endpoint_binding(
                        o["endpoint"], o["point"], o["observed"], observations, endpoints
                    )
                    actual = read_value(o["observed"], values)
                    expected = o["expected"]
                    output = (
                        []
                        if actual["kind"] == "sequence" or expected["kind"] == "sequence"
                        else [actual, expected]
                    )
                    equal = equal_data(actual, expected)
                    status, reason = (
                        ("MET", "Selected exact witness agrees; no universal fidelity assertion")
                        if equal
                        else (
                            "NOT_MET",
                            "Independent exact witness contradicts the selected interpretation",
                        )
                    )
                elif kind == "transport":
                    require(
                        o["strength"] == "audited",
                        "Formal byte-decoder proof integration unsupported; audited transport cannot replace it",
                    )
                    rows = [
                        r for r in records(o["artifact_id"]) if r["record_id"] == o["record_id"]
                    ]
                    require(len(rows) == 1, "Exact source record missing or duplicated")
                    actual = read_value(o["observed"], values)
                    output = (
                        []
                        if actual["kind"] == "sequence" or rows[0]["value"]["kind"] == "sequence"
                        else [actual, rows[0]["value"]]
                    )
                    status = (
                        "MET"
                        if canonical.dumps(actual) == canonical.dumps(rows[0]["value"])
                        else "NOT_MET"
                    )
                    reason = (
                        "Audited exact read-back with named decoding trust boundary"
                        if status == "MET"
                        else "Typed source-to-literal mismatch"
                    )
                elif kind == "membership":
                    check_endpoint_binding(
                        o["observation"]["endpoint"],
                        o["observation"]["point"],
                        o["observed_records"],
                        observations,
                        endpoints,
                    )
                    complete = read_value(o["observed_records"], values)["records"]
                    expected = records(o["artifact_id"])
                    a = [canonical.dumps(r) for r in expected]
                    c = [canonical.dumps(r) for r in complete]
                    same_observed = equal_records(a, c, o["semantics"])
                    if not same_observed:
                        status, reason = (
                            "NOT_MET",
                            "Observed complete universe differs from the independent source selection",
                        )
                    else:
                        actual_members = [
                            {
                                "record_id": app["record_id"],
                                "value": read_value(app["value"], values),
                            }
                            for app in o["applications"]
                        ]
                        b = [canonical.dumps(r) for r in actual_members]
                        if o["semantics"] == "set":
                            require(
                                len(a) == len(set(a)) and len(b) == len(set(b)),
                                "Duplicate member under set semantics",
                            )
                        same = equal_records(a, b, o["semantics"])
                        status, reason = (
                            (
                                "MET",
                                "Audited exact-records-v1 transport; complete observed membership/partition reconciled; byte-decoder correctness remains trusted",
                            )
                            if same
                            else (
                                "NOT_MET",
                                "Missing, extra, substituted or reordered declared applications",
                            )
                        )
                    if status == "MET":
                        for app in o["applications"]:
                            if app["disposition"] == "admitted":
                                require(
                                    app["endpoint"] in endpoints,
                                    "Concrete application endpoint missing",
                                )
                                binding = app["binding"]
                                check_endpoint_binding(
                                    app["endpoint"],
                                    binding["point"],
                                    app["value"],
                                    observations,
                                    endpoints,
                                    form=binding["form"],
                                    instance_argument=binding["instance_argument"],
                                )
                            elif app["disposition"] == "excluded":
                                require(
                                    reviewed(app["exclusion_review"]),
                                    "Exclusion policy review unresolved",
                                )
                            else:
                                require(
                                    o["allow_unresolved"],
                                    "Unresolved cases retained in denominator; full batch closure incomplete",
                                )
                else:
                    status, reason, output = report_values(
                        o, values, obligations, observations, endpoints
                    )
            except ClaimError as exc:
                status, reason = "INCOMPLETE", str(exc)
        direct[name] = {
            "obligation_id": name,
            "status": status,
            "evidence_kind": kinds[o["kind"]] if current else "unresolved",
            "reason": reason,
            "artifact_digests": sorted(set(facts.evidence_digests))
            if current and o["kind"] != "unformalized"
            else [],
            "values": output,
        }
    dependencies = {n: set(o["depends_on"]) for n, o in obligations.items()}
    # A cycle of independently checked proof endpoints has a real proof
    # foundation. Preserve the original edges; remove only internal scheduling
    # dependencies in the local evaluation projection.
    closures = {n: reachable([n], obligations) for n in obligations}
    grouped: set[str] = set()
    for name in obligations:
        if name in grouped:
            continue
        component = {n for n in closures[name] if name in closures[n]}
        grouped |= component
        if all(
            obligations[n]["kind"] == "proof" and direct[n]["status"] == "MET" for n in component
        ):
            external = {d for n in component for d in dependencies[n] if d not in component}
            for n in component:
                dependencies[n] = external
    # Start below every unsupported conclusion. Only statuses participate in
    # convergence; explanations must not retain intermediate scheduling states.
    statuses = {
        n: "NOT_MET" if row["status"] == "NOT_MET" else "INCOMPLETE" for n, row in direct.items()
    }
    for _ in range(len(obligations) + 1):
        changed = False
        for name in obligations:
            prerequisites = [statuses[n] for n in dependencies[name]]
            next_status = (
                "NOT_MET"
                if direct[name]["status"] == "NOT_MET" or "NOT_MET" in prerequisites
                else "MET"
                if direct[name]["status"] == "MET" and all(s == "MET" for s in prerequisites)
                else "INCOMPLETE"
            )
            if next_status != statuses[name]:
                statuses[name] = next_status
                changed = True
        if not changed:
            break
    findings = []
    for name, row in direct.items():
        reason = row["reason"]
        if statuses[name] != row["status"]:
            prerequisite = "adverse" if statuses[name] == "NOT_MET" else "unresolved"
            # No recursive explanation or fan-out-dependent blocker list.
            # This identifies propagated failure without refuting a theorem
            # whose own checked observation remains MET.
            reason = (
                f"Required prerequisite {prerequisite}; direct evidence {row['status']}: " + reason
            )
        findings.append({**row, "status": statuses[name], "reason": reason})
    return findings


def assess_claims(plan: ValidatedClaimPlan, facts: VerifiedClaimFacts) -> dict[str, Any]:
    from formal_code.claim_contracts import validate_document

    require(
        type(plan) is ValidatedClaimPlan and type(facts) is VerifiedClaimFacts,
        "An immutable selected plan and claim facts are required",
    )
    p = plan.to_dict()
    findings = reconcile_claim_evidence(plan, facts)
    by_id = indexed(findings, "obligation_id")
    obligations = indexed(p["obligations"], "obligation_id")
    claims = []
    for claim in p["claims"]:
        selected = sorted(reachable(claim["obligations"], obligations))
        claims.append(
            {
                "claim_id": claim["claim_id"],
                "status": disposition([by_id[n]["status"] for n in selected]),
                "obligations": selected,
                "residual_assumptions": claim["premises"],
            }
        )
    decision = disposition([c["status"] for c in claims])
    complete = (
        facts.operational_complete
        and facts.provenance in {"observed", "retained-qualified"}
        and facts.bindings == canonical.dumps(p["bindings"])
        and facts.collection_digest is not None
    )
    if decision == "MET" and not complete:
        decision = "INCOMPLETE"
    result = {
        "schema_version": "ClaimAssuranceV1",
        "plan_digest": p["plan_digest"],
        "attempt_id": facts.attempt_id,
        "collection_digest": facts.collection_digest,
        "assessment_implementation_digest": facts.implementation_digest,
        "bindings": p["bindings"],
        "disposition": decision,
        "claims": claims,
        "findings": findings,
        "historical_evidence": sorted(set(facts.historical_evidence) | set(facts.evidence_digests))
        if facts.bindings != canonical.dumps(p["bindings"])
        or facts.provenance not in {"observed", "retained-qualified"}
        else sorted(set(facts.historical_evidence)),
        "operational_complete": complete,
        "assurance_status": "INCOMPLETE",
        "consumer_acceptance": "NOT_ASSERTED",
    }
    result["sidecar_digest"] = digest_body(result, "sidecar_digest")
    return validate_document(result)
