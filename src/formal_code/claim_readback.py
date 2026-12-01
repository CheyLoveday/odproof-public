"""Decode selected inspector rows without granting execution provenance.

The Linux shell must authenticate the producer, checked coverage, protected
selection and actual bytes before promoting these rows to observed facts.
This module performs no file access, Lean execution, or provider effects.
"""

from dataclasses import dataclass
from typing import Any, cast

from formal_code import claim_closure, claim_json
from formal_code.claim_closure import ValidatedClaimPlan
from formal_code.claim_contracts import names
from formal_code.claim_json import ClaimError


def require(condition: object, message: str) -> None:
    if not condition:
        raise ClaimError("CLAIM_READBACK", message)


def encoded_readback_size(value: object) -> int:
    """Exact supported Lean 4.35 Json.compress size; outer rows are bulk data."""
    if type(value) is list:
        require(len(value) <= 512, "Bounded read-back row inventory required")
        return 2 + max(0, len(value) - 1) + sum(encoded_readback_size(row) for row in value)
    size = len(claim_json.dumps(value)) - 1

    def extra(item: object) -> int:
        if type(item) is str:
            return 4 * sum(item.count(c) for c in "\b\t\f")
        if type(item) is list:
            return sum(extra(child) for child in item)
        if type(item) is dict:
            return sum(extra(k) + extra(v) for k, v in item.items())
        return 0

    return size + extra(value)


@dataclass(frozen=True, slots=True)
class DecodedClaimReadback:
    """Validated row bytes, not authenticated or complete verification evidence."""

    endpoints: tuple[str, ...]
    literals: tuple[tuple[str, bytes], ...]
    endpoint_observations: tuple[tuple[str, bytes], ...]
    complete_inventory: bool


def decode_claim_readback(
    plan: ValidatedClaimPlan,
    readback: object,
    *,
    checked_endpoints: tuple[str, ...],
    protected_definitions: tuple[str, ...],
) -> DecodedClaimReadback:
    require(type(plan) is ValidatedClaimPlan, "An independently selected claim plan is required")
    require(type(readback) is dict, "Inspector object required")
    require(
        type(checked_endpoints) is tuple and type(protected_definitions) is tuple,
        "Independently selected immutable coverage is required",
    )
    names(list(checked_endpoints), empty=True)
    names(list(protected_definitions), empty=True)
    selected = plan.to_dict()
    require(set(selected["targets"]) <= set(checked_endpoints), "Checked endpoint coverage missing")
    require(
        set(selected["protected_definitions"]) == set(protected_definitions),
        "Protected selection differs from the claim plan",
    )
    row = cast(dict[str, Any], readback)
    version = row.get("claim_readback_version")
    require(
        type(version) is str and version in {"endpoint-syntax-v1", "endpoint-syntax-v2"},
        "Unsupported claim read-back version",
    )
    targets = names(row.get("theorem_targets"), empty=True)
    require(set(targets) == set(selected["targets"]), "Inspector target selection differs")
    values, bindings = row.get("literal_definitions"), row.get("endpoint_bindings")
    require(
        type(values) is list and len(values) <= len(protected_definitions),
        "Bounded literal read-back required",
    )
    require(
        type(bindings) is list and len(bindings) <= len(targets),
        "Bounded endpoint bindings required",
    )
    literals: list[tuple[str, bytes]] = []
    observations: list[tuple[str, bytes]] = []
    for value in cast(list[dict[str, Any]], values):
        require(
            type(value) is dict
            and set(value) == {"name", "value"}
            and type(value["name"]) is str
            and value["name"] in protected_definitions,
            "Literal read-back is not protected",
        )
        claim_closure.validate_literal(value["value"])
        literals.append((value["name"], claim_json.dumps(value["value"])))
    for binding in cast(list[dict[str, Any]], bindings):
        require(
            type(binding) is dict
            and set(binding) == {"name", "binding"}
            and type(binding["name"]) is str
            and binding["name"] in targets,
            "Endpoint binding is outside checked selection",
        )
        observed = binding["binding"]
        claim_closure.validate_endpoint_observation(observed)
        references = claim_closure.references(
            {"function": observed["function"], "arguments": observed["arguments"]}
        )
        if observed["result"] is not None:
            references |= {n for n in observed["result"].values() if n is not None}
        require(
            references <= set(protected_definitions),
            "Endpoint references unselected protected definitions",
        )
        observations.append((binding["name"], claim_json.dumps(observed)))
    require(
        len(literals) == len({n for n, _ in literals})
        and len(observations) == len({n for n, _ in observations}),
        "Duplicate read-back identity",
    )
    if version == "endpoint-syntax-v2":
        require(
            row.get("claim_readback_inventory_complete") is True,
            "Claim read-back inventory is incomplete",
        )
        for key, present, expected in (
            ("literal_refusals", [n for n, _ in literals], protected_definitions),
            ("endpoint_refusals", [n for n, _ in observations], targets),
        ):
            refused = row.get(key)
            require(
                type(refused) is list
                and len(refused) <= 512
                and all(
                    type(item) is dict
                    and set(item) == {"name", "reason"}
                    and type(item["name"]) is str
                    and type(item["reason"]) is str
                    and item["reason"] in {"capacity", "unsupported-syntax"}
                    for item in refused
                ),
                "Closed bounded read-back refusals required",
            )
            refused_names = [r["name"] for r in cast(list[dict[str, str]], refused)]
            require(
                len(refused_names) == len(set(refused_names))
                and not set(refused_names).intersection(present)
                and set(refused_names) | set(present) == set(expected),
                "Every selected observation must be readable or explicitly refused",
            )
        for key in ("literal_definitions", "endpoint_bindings"):
            require(
                encoded_readback_size(row[key]) <= 1024**2,
                "Complete read-back array exceeds shared capacity",
            )
    return DecodedClaimReadback(
        tuple(targets), tuple(literals), tuple(observations), version == "endpoint-syntax-v2"
    )
