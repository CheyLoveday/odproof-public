"""Pure reconciliation of separately produced inventories, never their authentication."""

from dataclasses import dataclass
from hashlib import sha256
from json import dumps, loads
from re import fullmatch
from typing import Any

from formal_code import claim_json as canonical
from formal_code.claim_json import ClaimError


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ClaimError("COVERAGE_INVALID", message)


def names(value: Any) -> frozenset[str]:
    require(type(value) is list, "Expected a name list")
    require(all(type(n) is str and 0 < len(n) <= 4096 for n in value), "Invalid name")
    for name in value:
        canonical._check_string(name)
    return frozenset(value)


def inventory_document(raw: bytes, *, max_bytes: int = 32 * 1024**2) -> Any:
    """Bulk observations have their own byte bound; public contract bounds stay fixed."""
    require(type(max_bytes) is int and max_bytes > 0, "Invalid selected inventory capacity")
    require(type(raw) is bytes and len(raw) <= max_bytes, "Inventory byte cap")
    try:
        text = raw.decode("utf-8")
        canonical._check_nesting(text)
        return loads(
            text,
            object_pairs_hook=canonical._object_pairs,
            parse_int=canonical._parse_integer,
            parse_float=canonical._reject_number,
            parse_constant=canonical._reject_number,
        )
    except (ValueError, UnicodeError, RecursionError) as error:
        raise ClaimError("COVERAGE_INVALID", "Malformed inventory JSON") from error


def inventory_bytes(value: Any, *, max_bytes: int) -> bytes:
    """Canonical spelling for bulk observations, separate from small contracts.

    Callers validate their closed row schemas. The selected byte allowance and
    contained validator memory bound the graph, rather than the contract codec's
    100,000-node metadata allowance.
    """
    raw = (
        dumps(value, sort_keys=True, ensure_ascii=False, allow_nan=False, separators=(",", ":"))
        + "\n"
    ).encode("utf-8")
    inventory_document(raw, max_bytes=max_bytes)
    return raw


def units(value: Any) -> dict[str, frozenset[str]]:
    require(type(value) is list and bool(value), "Empty or invalid declaration inventory")
    result = {}
    for row in value:
        require(type(row) is dict and set(row) == {"name", "references"}, "Invalid unit")
        name = row["name"]
        names([name])
        require(name not in result, "Duplicate declaration")
        result[name] = names(row["references"])
    return result


def exclusions(value: Any) -> dict[str, tuple[str, str]]:
    """Validate retained nonlogical observations; legacy evidence has none.

    The trusted Lean producer classifies using declaration safety metadata. A
    name pattern cannot justify exclusion, and these observations may never
    replace an explicitly selected endpoint or a logical dependency.
    """
    require(type(value) is dict, "Expected producer inventory")
    if set(value) == {"modules", "units"}:
        return {}
    require(
        set(value) == {"schema_version", "modules", "units", "excluded"}
        and value["schema_version"] == "LogicalInventoryV2",
        "Expected inventory shape/version",
    )
    require(type(value["excluded"]) is list, "Invalid nonlogical inventory")
    result = {}
    for row in value["excluded"]:
        require(
            type(row) is dict and set(row) == {"module", "name", "safety"},
            "Invalid nonlogical declaration",
        )
        names([row["name"], row["module"]])
        require(
            type(row["safety"]) is str and row["safety"] in {"unsafe", "partial"},
            "Only nonlogical safety metadata permits exclusion",
        )
        require(row["name"] not in result, "Duplicate excluded declaration")
        result[row["name"]] = (row["module"], row["safety"])
    return result


@dataclass(frozen=True)
class Coverage:
    missing: tuple[str, ...]
    extra: tuple[str, ...]
    conflicting: tuple[str, ...]

    @property
    def matches(self) -> bool:
        """Graph agreement only; not DEPENDENCY_COMPLETE or proof acceptance."""
        return not (self.missing or self.extra or self.conflicting)


def reconcile(
    expected: bytes,
    observed: bytes,
    selected_modules: tuple[str, ...],
    *,
    allow_import_only: bool = False,
    max_bytes: int = 32 * 1024**2,
) -> Coverage:
    """Expected data must come from a protected producer over the frozen build.

    The observed input is a trusted parser's report over serialized export bytes.
    Neither raw candidate metadata nor equal totals establish these provenances.
    A reference proof may use different edges; its ownership and protected
    interfaces require separate comparison against independent selections.
    """
    require(type(allow_import_only) is bool, "Exact import-only policy required")
    require(type(selected_modules) is tuple and bool(selected_modules), "No selected modules")
    selected = names(list(selected_modules))
    require(len(selected) == len(selected_modules), "Duplicate selected module")
    expected_data = inventory_document(expected, max_bytes=max_bytes)
    actual_data = inventory_document(observed, max_bytes=max_bytes)
    excluded = exclusions(expected_data)
    require(type(actual_data) is dict and "units" in actual_data, "Observed inventory shape")
    modules = expected_data["modules"]
    require(type(modules) is list and bool(modules), "Empty module inventory")
    roots: dict[str, frozenset[str]] = {}
    declarations: set[str] = set()
    for row in modules:
        require(type(row) is dict and set(row) == {"name", "declarations"}, "Invalid module")
        name = row["name"]
        names([name])
        require(name not in roots, "Duplicate module")
        declared = names(row["declarations"])
        require(
            (allow_import_only or bool(declared)) and len(declared) == len(row["declarations"]),
            "Empty/duplicate module declarations",
        )
        require(not declarations.intersection(declared), "Ambiguous declaration ownership")
        roots[name] = declared
        declarations.update(declared)
    require(set(roots) == selected, "Configured module omitted or substituted")
    expected_units = units(expected_data["units"])
    expected_names = frozenset(expected_units)
    require(
        all(module in roots for module, _ in excluded.values())
        and not (excluded.keys() & (declarations | expected_names)),
        "Nonlogical partition conflicts with logical coverage/ownership",
    )
    require(declarations <= expected_names, "Expected project declaration absent")
    require(
        all(refs <= expected_names for refs in expected_units.values()),
        "Expected closure incomplete",
    )
    actual_units = units(actual_data["units"])
    actual_names = frozenset(actual_units)
    missing = set(expected_names - actual_names)
    for refs in actual_units.values():
        missing.update(refs - actual_names)
    return Coverage(
        tuple(sorted(missing)),
        tuple(sorted(actual_names - expected_names)),
        tuple(
            sorted(n for n in actual_names & expected_names if actual_units[n] != expected_units[n])
        ),
    )


def bind_export(
    frozen_sources: dict[str, str],
    observed_sources: dict[str, str],
    export: bytes,
    recorded_export_sha256: str,
) -> str:
    """Check trusted producer observations, without authenticating their origin."""
    for source_map in (frozen_sources, observed_sources):
        require(type(source_map) is dict and bool(source_map), "Missing source binding")
        for path, digest in source_map.items():
            require(type(path) is str and bool(path), "Invalid source identity")
            require(
                type(digest) is str and fullmatch(r"[0-9a-f]{64}", digest) is not None,
                "Invalid source digest",
            )
    require(frozen_sources == observed_sources, "Source binding changed")
    require(type(export) is bytes and bool(export), "Missing export")
    digest = sha256(export).hexdigest()
    require(digest == recorded_export_sha256, "Stale or substituted export")
    return digest


def project_ownership(
    reference: bytes,
    candidate: bytes,
    selected_modules: tuple[str, ...],
    targets: tuple[str, ...],
    protected: tuple[str, ...],
    dependency_protected: tuple[str, ...] = (),
    *,
    candidate_modules: tuple[str, ...] | None = None,
    max_bytes: int = 32 * 1024**2,
) -> dict[str, str]:
    """Validate both complete producer inventories and source-owned endpoints.

    A separate candidate module selection admits an independently authored
    reference layout. Otherwise the reference still fixes full ownership.
    Dependency-owned protected bodies require an explicit reviewed exception.
    """
    require(
        all(type(value) is tuple for value in (targets, protected, dependency_protected)),
        "Immutable explicit endpoint/protection selections required",
    )
    for value in (targets, protected, dependency_protected):
        require(len(names(list(value))) == len(value), "Duplicate selected endpoint/protection")
    maps = []
    graphs = []
    excluded = []
    versions = []
    for raw, modules in (
        (reference, selected_modules),
        (candidate, selected_modules if candidate_modules is None else candidate_modules),
    ):
        d = inventory_document(raw, max_bytes=max_bytes)
        require(
            reconcile(raw, raw, modules, allow_import_only=True, max_bytes=max_bytes).matches,
            "Invalid producer graph",
        )
        maps.append({n: m["name"] for m in d["modules"] for n in m["declarations"]})
        graphs.append(units(d["units"]))
        excluded.append(exclusions(d))
        versions.append(d.get("schema_version"))
    if candidate_modules is None:
        require(maps[0] == maps[1], "Reference/candidate declaration ownership differs")
    require(
        versions[0] == versions[1]
        and (candidate_modules is not None or excluded[0] == excluded[1]),
        "Reference/candidate nonlogical observations differ",
    )
    shared_owned = maps[0].keys() & maps[1].keys()
    require(set(targets) <= shared_owned, "Selected target is not owned by project roots")
    require(set(dependency_protected) <= set(protected), "Unselected dependency protection")
    require(
        not set(dependency_protected) & (maps[0].keys() | maps[1].keys()),
        "Dependency exception is project-owned",
    )
    require(
        set(protected) - set(dependency_protected) <= shared_owned,
        "Unapproved dependency-owned protection",
    )
    require(all(set(protected) <= g.keys() for g in graphs), "Protected definition absent")
    return maps[1]
