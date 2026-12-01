"""Only the four preserved closed claim wire contracts; no evidence authentication.

The trusted schema is packaged data, never a candidate-supplied schema. The
validator is extracted from the donor's existing trusted subset interpreter.
"""

import hashlib
import re
from dataclasses import dataclass
from importlib.resources import files
from typing import Any, cast

from formal_code import claim_json as canonical
from formal_code.claim_json import ClaimError

MAX_REQUEST_BYTES = 1_048_576
MAX_RESULT_BYTES = 8_388_608


def schema_document() -> dict[str, Any]:
    # Return a fresh object: caller mutation cannot alter subsequent validation.
    return cast(
        dict[str, Any],
        canonical.loads(
            files("formal_code").joinpath("claim_contracts.json").read_bytes(),
            require_canonical=False,
        ),
    )


def _fail(message: str, path: str = "$") -> None:
    raise ClaimError("SCHEMA_INVALID", f"{path}: {message}")


def _validate(schema: dict[str, Any], value: Any, definitions: dict[str, Any], path: str) -> None:
    """Interpret only the trusted, generated subset; never user-supplied schemas."""
    if "$ref" in schema:
        reference = schema["$ref"]
        if not reference.startswith("#/$defs/") or reference[8:] not in definitions:
            _fail("unsupported internal schema reference", path)
        _validate(definitions[reference[8:]], value, definitions, path)
        return
    if "oneOf" in schema:
        matching = 0
        for alternative in schema["oneOf"]:
            try:
                _validate(alternative, value, definitions, path)
                matching += 1
            except ClaimError:
                continue
        if matching != 1:
            _fail("expected exactly one closed variant", path)
        return
    if "const" in schema:
        expected = schema["const"]
        if type(value) is not type(expected) or value != expected:
            _fail("literal does not match", path)
    if "enum" in schema and value not in schema["enum"]:
        _fail("value is outside the versioned enumeration", path)
    kind = schema.get("type")
    if kind == "null":
        if value is not None:
            _fail("expected null", path)
    elif kind == "boolean":
        if type(value) is not bool:
            _fail("expected a Boolean", path)
    elif kind == "integer":
        if type(value) is not int or not schema.get("minimum", -(2**63)) <= value <= schema.get(
            "maximum", 2**63 - 1
        ):
            _fail("expected a bounded exact integer, never a Boolean", path)
    elif kind == "string":
        if type(value) is not str:
            _fail("expected a string", path)
        if (
            not schema.get("minLength", 0)
            <= len(value)
            <= schema.get("maxLength", MAX_RESULT_BYTES)
        ):
            _fail("string character bound exceeded", path)
        if len(value.encode("utf-8")) > schema.get("x-maxUtf8Bytes", MAX_RESULT_BYTES):
            _fail("string UTF-8 byte bound exceeded", path)
        if "pattern" in schema and re.fullmatch(schema["pattern"], value) is None:
            _fail("string identity does not match", path)
    elif kind == "array":
        if (
            type(value) is not list
            or not schema.get("minItems", 0) <= len(value) <= schema["maxItems"]
        ):
            _fail("expected an array within its item bounds", path)
        if schema.get("uniqueItems") and len({canonical.dumps(item) for item in value}) != len(
            value
        ):
            _fail("duplicate array item", path)
        for index, item in enumerate(value):
            _validate(schema["items"], item, definitions, f"{path}[{index}]")
    elif kind == "object":
        if type(value) is not dict:
            _fail("expected a closed object", path)
        properties = schema["properties"]
        if set(value) != set(schema["required"]) or set(value) != set(properties):
            _fail("missing or unknown object fields", path)
        for name, item in value.items():
            _validate(properties[name], item, definitions, f"{path}.{name}")
    elif kind is not None:
        _fail("unsupported trusted schema type", path)


def relative_path(value: str) -> str:
    """Validate a logical portable bundle path as data, without resolving it."""
    if type(value) is not str or not value:
        raise ClaimError("PATH_INVALID", "path must be a bounded string")
    try:
        encoded = value.encode("utf-8")
    except UnicodeEncodeError as error:
        raise ClaimError("PATH_INVALID", "path contains a surrogate") from error
    if len(encoded) > 4096:
        raise ClaimError("PATH_INVALID", "path must be a bounded string")
    if any(ord(char) < 32 for char in value) or "\\" in value or ":" in value:
        raise ClaimError("PATH_INVALID", "path contains a control or nonportable separator")
    if any(part in ("", ".", "..") for part in value.split("/")):
        raise ClaimError("PATH_INVALID", "path is absolute, traversing or ambiguous")
    return value


def validate_document(value: object, *, strict_claim_inputs: bool = True) -> dict[str, Any]:
    """Return a detached validated JSON copy; this is not evidence authentication."""
    raw = canonical.dumps(value)
    if len(raw) > MAX_RESULT_BYTES:
        raise ClaimError("CONTRACT_TOO_LARGE", "contract exceeds the maximum result bytes")
    document = canonical.loads(raw, max_bytes=MAX_RESULT_BYTES)
    if type(document) is not dict or type(document.get("schema_version")) is not str:
        _fail("missing schema version")
    definitions = schema_document()["$defs"]
    document = cast(dict[str, Any], document)
    kind = document["schema_version"]
    if kind not in definitions:
        _fail("unknown contract version")
    if kind not in {"LeanResultV1", "ClaimAssuranceV1"} and len(raw) > MAX_REQUEST_BYTES:
        raise ClaimError("CONTRACT_TOO_LARGE", "contract exceeds the request byte limit")
    _validate(definitions[kind], document, definitions, "$")
    from formal_code import claim_closure

    if kind == "ClaimAssuranceV1":
        claim_closure.validate_assurance_content(document)
    else:
        claim_closure.validate_plan_content(document, strict_claim_inputs=strict_claim_inputs)
    return document


@dataclass(frozen=True, slots=True)
class Contract:
    """Immutable canonical wire value. Creation validates, but never attests truth."""

    canonical_bytes: bytes

    def __post_init__(self) -> None:
        value = canonical.loads(self.canonical_bytes, max_bytes=MAX_RESULT_BYTES)
        validate_document(value)

    @property
    def schema_version(self) -> str:
        return cast(str, self.to_dict()["schema_version"])

    @property
    def sha256(self) -> str:
        return hashlib.sha256(self.canonical_bytes).hexdigest()

    def to_dict(self) -> dict[str, Any]:
        return cast(
            dict[str, Any], canonical.loads(self.canonical_bytes, max_bytes=MAX_RESULT_BYTES)
        )


def parse_contract(data: bytes, *, expected_version: str | None = None) -> Contract:
    contract = Contract(data)
    if expected_version is not None and contract.schema_version != expected_version:
        raise ClaimError("VERSION_MISMATCH", "contract version differs from expected input")
    return contract


def make_contract(value: object) -> Contract:
    return Contract(canonical.dumps(value))


def names(value: object, *, empty: bool = False) -> list[str]:
    """Bound opaque declaration identities, without imposing Python syntax.

    Exact checked coverage supplies authority; names are never executable code.
    The native inspector must preserve these exact names through its codec.
    """
    _require(
        type(value) is list and len(value) <= 20000 and (empty or bool(value)),
        "Bounded explicit name list required",
    )
    value = cast(list[str], value)
    _require(
        all(
            type(n) is str
            and 0 < len(n) <= 1024
            and all(part for part in n.split("."))
            and not any(ord(character) < 32 or ord(character) == 127 for character in n)
            and not any(0xD800 <= ord(character) <= 0xDFFF for character in n)
            for n in value
        )
        and len(value) == len(set(value)),
        "Invalid or duplicate Lean names",
    )
    return value


def _require(condition: object, message: str) -> None:
    if not condition:
        raise ClaimError("CLAIM_INVALID", message)
