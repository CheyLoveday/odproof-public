"""Pure canonical JSON wire encoding and content digests.

Only exact built-in JSON value types are accepted. Integers are signed 64-bit;
floats and Unicode surrogate code points are rejected. MAX_DEPTH is the largest
value-path depth, with the root at zero. MAX_NODES counts values and object keys,
including repeated shared values once per encoded occurrence. These aggregate
limits are independent of the caller-selected wire-byte limit in ``loads``.
"""

import hashlib
import json
from typing import NoReturn, cast


class ClaimError(ValueError):
    """Rejected closed claim input; labels never authenticate evidence."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(message)


type JSONValue = None | bool | int | str | list[JSONValue] | dict[str, JSONValue]

MIN_INTEGER = -(2**63)
MAX_INTEGER = 2**63 - 1
MAX_DEPTH = 64
MAX_NODES = 100_000
DEFAULT_MAX_BYTES = 1_048_576


def _fail(code: str, message: str) -> NoReturn:
    raise ClaimError(code, message)


def _check_string(value: str) -> None:
    if any(0xD800 <= ord(character) <= 0xDFFF for character in value):
        _fail("CANONICAL_UNICODE", "JSON strings must contain Unicode scalar values")


def _count_node(budget: list[int]) -> None:
    budget[0] += 1
    if budget[0] > MAX_NODES:
        _fail("CANONICAL_NODES", "JSON value exceeds the aggregate node limit")


def _normalize(value: object, depth: int, budget: list[int], ancestors: set[int]) -> JSONValue:
    if depth > MAX_DEPTH:
        _fail("CANONICAL_DEPTH", "JSON value exceeds the maximum depth")
    _count_node(budget)
    value_type = type(value)
    if value is None:
        return None
    if value_type is bool:
        return cast(bool, value)
    if value_type is int:
        integer = cast(int, value)
        if not MIN_INTEGER <= integer <= MAX_INTEGER:
            _fail("CANONICAL_INTEGER", "JSON integer is outside the signed 64-bit range")
        return integer
    if value_type is str:
        string = cast(str, value)
        _check_string(string)
        return string
    if value_type not in (dict, list):
        _fail("CANONICAL_TYPE", "Only exact built-in JSON value types are permitted")

    identity = id(value)
    if identity in ancestors:
        _fail("CANONICAL_CYCLE", "JSON value contains a container cycle")
    ancestors.add(identity)
    try:
        if value_type is list:
            return [
                _normalize(child, depth + 1, budget, ancestors)
                for child in cast(list[object], value)
            ]
        pairs: list[tuple[str, object]] = []
        for key, child in cast(dict[object, object], value).items():
            if type(key) is not str:
                _fail("CANONICAL_KEY", "JSON object keys must be exact strings")
            string_key = key
            _check_string(string_key)
            _count_node(budget)
            pairs.append((string_key, child))
        pairs.sort(key=lambda pair: pair[0].encode("utf-8"))
        return {key: _normalize(child, depth + 1, budget, ancestors) for key, child in pairs}
    finally:
        ancestors.remove(identity)


def dumps(value: object) -> bytes:
    """Return canonical UTF-8 JSON bytes with exactly one terminal LF.

    Input is validated and copied without mutation. Key order is lexicographic
    order of decoded UTF-8 key bytes; Unicode is never normalized.
    """
    try:
        normalized = _normalize(value, 0, [0], set())
        encoded = json.dumps(normalized, ensure_ascii=False, allow_nan=False, separators=(",", ":"))
        return encoded.encode("utf-8") + b"\n"
    except RecursionError as error:
        raise ClaimError("CANONICAL_DEPTH", "JSON nesting cannot be processed") from error


def _parse_integer(token: str) -> int:
    digits = token[1:] if token.startswith("-") else token
    if len(digits) > 19:
        _fail("CANONICAL_INTEGER", "JSON integer is outside the signed 64-bit range")
    integer = int(token)
    if not MIN_INTEGER <= integer <= MAX_INTEGER:
        _fail("CANONICAL_INTEGER", "JSON integer is outside the signed 64-bit range")
    return integer


def _reject_number(token: str) -> NoReturn:
    _fail("CANONICAL_NUMBER", "Floating and nonfinite JSON numbers are forbidden")


def _object_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    value: dict[str, object] = {}
    for key, child in pairs:
        _check_string(key)
        if key in value:
            _fail("CANONICAL_DUPLICATE", "JSON object has a duplicate decoded key")
        value[key] = child
    return value


def _check_nesting(text: str) -> None:
    """Bound container nesting before the standard decoder allocates a tree."""
    depth = 0
    in_string = False
    escaped = False
    for character in text:
        if in_string:
            if escaped:
                escaped = False
            elif character == "\\":
                escaped = True
            elif character == '"':
                in_string = False
        elif character == '"':
            in_string = True
        elif character in "[{":
            depth += 1
            if depth > MAX_DEPTH + 1:
                _fail("CANONICAL_DEPTH", "JSON value exceeds the maximum depth")
        elif character in "]}":
            depth -= 1


def loads(
    data: bytes,
    *,
    max_bytes: int = DEFAULT_MAX_BYTES,
    require_canonical: bool = True,
) -> object:
    """Decode bounded JSON, rejecting noncanonical wire spelling by default.

    ``require_canonical=False`` permits alternate JSON spellings only; duplicate
    keys, floats, invalid Unicode, unsupported types and bounds still fail.
    The returned ordinary JSON containers are a new value owned by the caller.
    """
    if type(data) is not bytes:
        _fail("CANONICAL_INPUT", "JSON wire input must be exact bytes")
    if type(max_bytes) is not int or not 1 <= max_bytes <= MAX_INTEGER:
        _fail("CANONICAL_LIMIT", "Wire byte limit must be a positive exact integer")
    if type(require_canonical) is not bool:
        _fail("CANONICAL_OPTION", "Canonical mode must be an exact boolean")
    if len(data) > max_bytes:
        _fail("CANONICAL_BYTES", "JSON wire input exceeds the selected byte limit")
    if data.startswith(b"\xef\xbb\xbf"):
        _fail("CANONICAL_UTF8", "JSON wire input must not contain a UTF-8 BOM")
    try:
        text = data.decode("utf-8", errors="strict")
    except UnicodeDecodeError as error:
        raise ClaimError("CANONICAL_UTF8", "JSON wire input is not valid UTF-8") from error
    _check_nesting(text)
    try:
        value = json.loads(
            text,
            object_pairs_hook=_object_pairs,
            parse_int=_parse_integer,
            parse_float=_reject_number,
            parse_constant=_reject_number,
        )
    except ClaimError:
        raise
    except (json.JSONDecodeError, RecursionError) as error:
        raise ClaimError("CANONICAL_JSON", "JSON wire input cannot be decoded") from error
    canonical = dumps(value)
    if require_canonical and canonical != data:
        _fail("CANONICAL_ENCODING", "JSON wire input differs from its canonical encoding")
    return value


def digest(value: object) -> str:
    """Hash the complete canonical value, including its terminal LF."""
    return hashlib.sha256(dumps(value)).hexdigest()


def digest_projection(value: dict[str, object], digest_field: str) -> str:
    """Hash a valid object with exactly the named top-level field omitted.

    The complete input must be a supported JSON value, even for the omitted
    field. The helper does not infer digest fields or strip nested digests.
    Schema-specific callers remain responsible for choosing the allowed field.
    """
    if type(value) is not dict or type(digest_field) is not str:
        _fail(
            "CANONICAL_PROJECTION",
            "Digest projection needs an exact object and field name",
        )
    _check_string(digest_field)
    if digest_field not in value:
        _fail("CANONICAL_PROJECTION", "Digest projection field is absent")
    normalized = _normalize(value, 0, [0], set())
    object_value = cast(dict[str, JSONValue], normalized)
    return digest({key: child for key, child in object_value.items() if key != digest_field})
