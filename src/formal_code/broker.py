"""Local admission boundary for the existing Modal adapter.

The caller can supply verification data. Only the service identity holds
credentials, selects capacity authority and owns the active run journal.
"""

from __future__ import annotations

import base64
import ctypes
import hashlib
import importlib.metadata
import io
import os
import shutil
import socket
import socketserver
import stat
import struct
import sys
import tarfile
import tempfile
import zipfile
from collections.abc import Callable, Iterable
from dataclasses import asdict, dataclass, field, replace
from pathlib import Path
from typing import IO, Any, Protocol, cast

from formal_code import modal_run as hosted
from formal_code import modal_worker, planning, source, verify
from formal_code.checkers import NANODA_BINARY_NAME, NanodaBinary
from formal_code.config import discover
from formal_code.native import Allocation, NativeError

_DEFAULT_SOCKET = "/private/var/db/odproof-submit/submit.sock"
_PROGRESS = Callable[[str], None] | None


class Readable(Protocol):
    def read(self, size: int, /) -> bytes: ...


class Writable(Protocol):
    def write(self, data: bytes, /) -> int: ...


def _receive(stream: io.BufferedIOBase | IO[bytes]) -> dict[str, Any]:
    line = stream.readline(hosted._CONTROL_BYTES + 1)
    if not line.endswith(b"\n"):
        raise NativeError("Missing or oversized broker record")
    return hosted._control(line)


def _send(stream: io.BufferedIOBase | IO[bytes], row: dict[str, Any]) -> None:
    stream.write(hosted._json(row))
    stream.flush()


def _copy(stream: Readable, destination: Writable, count: int) -> None:
    while count:
        chunk = stream.read(min(count, 1024**2))
        if not chunk:
            raise NativeError("Broker file transfer ended early")
        destination.write(chunk)
        count -= len(chunk)


def _uid(connection: socket.socket) -> int:
    if sys.platform == "darwin":
        uid, gid = ctypes.c_uint(), ctypes.c_uint()
        libc = ctypes.CDLL(None, use_errno=True)
        if libc.getpeereid(connection.fileno(), ctypes.byref(uid), ctypes.byref(gid)):
            raise NativeError("Cannot identify broker socket peer")
        return uid.value
    if sys.platform == "linux":
        option = socket.SO_PEERCRED
        return cast(
            int,
            struct.unpack("3i", connection.getsockopt(socket.SOL_SOCKET, option, 12))[1],
        )
    raise NativeError("This platform has no supported broker socket peer verification")


@dataclass(frozen=True)
class Policy:
    submit_uid: int
    app: str
    image: str
    volume: str
    archives: tuple[str, ...]
    image_environments: tuple[str, ...]
    nanoda_digests: tuple[str, ...]
    input_bytes: int
    retained_bytes: int
    state: Path
    budget: Path
    image_tools: dict[str, str] = field(default_factory=dict)

    def admit(self, uid: int) -> None:
        if uid != self.submit_uid:
            raise NativeError("Caller has no odProof submission authority")

    def select(self, options: hosted.ModalOptions, selection: dict[str, Any]) -> None:
        if (
            (options.app, options.image, options.volume) != (self.app, self.image, self.volume)
            or options.create_volume
            or (
                options.environment_archive is not None
                and options.environment_archive not in self.archives
            )
            or (
                selection.get("environment") is not None
                and selection["environment"] not in self.image_environments
            )
            or (
                selection.get("nanoda_binary_sha256") is not None
                and selection["nanoda_binary_sha256"] not in self.nanoda_digests
            )
        ):
            raise NativeError("Selected provider or dependency identity is outside broker policy")
        available = selection["allocation"]["storage_bytes"]
        if type(available) is not int or not 0 < available <= self.retained_bytes:
            raise NativeError("Selected evidence custody exceeds broker authority")


def _restore_inputs(bundle: Path, inputs: Path) -> dict[str, Any]:
    """Restore data only, discarding the submitter's runtime. Never extract tar paths directly."""
    with tarfile.open(bundle, "r:") as archive:
        names: set[str] = set()
        wire = None
        for member in archive:
            name = member.name
            source._path(name)
            if not member.isfile() or name in names:
                raise NativeError("Broker inputs must have unique regular members")
            names.add(name)
            if name.startswith("runtime/formal_code/"):
                continue
            body = archive.extractfile(member)
            if body is None:
                raise NativeError("Broker input member has no data")
            with body:
                if name == "wire.json":
                    wire = hosted._control(body.read(hosted._CONTROL_BYTES + 1))
                    continue
                if not (
                    name
                    in {
                        "candidate.tar",
                        "reference.tar",
                        verify._FROZEN_EXPORT_NAME,
                        NANODA_BINARY_NAME,
                    }
                    or name.startswith("claim-inputs/")
                ):
                    raise NativeError("Unrecognized broker input")
                path = inputs / name
                path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
                with path.open("xb") as output:
                    _copy(body, output, member.size)
        if wire is None:
            raise NativeError("Broker inputs lack the prepared selection")
        return wire


def _restore_project(inputs: Path, role: str, snapshot: dict[str, Any] | None) -> Path | None:
    if snapshot is None:
        return None
    path = inputs / role
    source.extract_snapshot(inputs / f"{role}.tar", path, expected=modal_worker.snapshot(snapshot))
    return path


def _decoded_input(inputs: Path, name: str, encoded: str) -> Path:
    path = inputs / name
    path.write_bytes(base64.b64decode(encoded, validate=True))
    return path


def _submit(
    policy: Policy,
    header: dict[str, Any],
    bundle: Path,
    inputs: Path,
    destination: Path,
    progress: _PROGRESS,
) -> dict[str, Any]:
    wire = _restore_inputs(bundle, inputs)
    if wire["run_id"] != destination.name:
        raise NativeError("Submitted input has a different run identity")
    selection = wire["selection"]
    options = hosted.ModalOptions(**header["options"])
    policy.select(options, selection)
    tools = dict(policy.image_tools)
    if "nanoda_binary_sha256" in selection:
        tools["tool:nanoda_bin"] = selection["nanoda_binary_sha256"]
    candidate = _restore_project(inputs, "candidate", wire["candidate_snapshot"])
    reference = _restore_project(inputs, "reference", wire["reference_snapshot"])
    retained = None
    if header["retained"] is not None:
        candidate = _decoded_input(inputs, "original-result.json", header["retained"]["result"])
        retained = _decoded_input(
            inputs, "original-acquisition.json", header["retained"]["acquisition"]
        )
    if candidate is None:
        candidate = inputs / verify._FROZEN_EXPORT_NAME
    expected = header["selection_sha256"]
    if not hosted._matches(expected, r"[0-9a-f]{64}"):
        raise NativeError("Broker requires an exact prepared selection digest")
    request = verify.VerificationRequest(
        project=candidate,
        destination=destination,
        reference=reference,
        allocation=Allocation(**selection["allocation"]),
        inspector_bytes=selection["inspector_bytes"],
        targets=tuple(selection["targets"]),
        protected_definitions=tuple(selection["protected_definitions"]),
        axiom_free_controls=tuple(selection["axiom_free_controls"]),
        dependency_protected_definitions=tuple(selection["dependency_protected_definitions"]),
        independent_reference_layout=selection.get("independent_reference_layout", False),
        environment=Path(selection["environment"])
        if selection["environment"] is not None
        else None,
        auxiliary_files=tuple(selection["auxiliary_files"]),
        run_id=destination.name,
        claims=inputs / "claim-inputs/plan.json" if selection["claims"] else None,
        nanoda_binary=(
            NanodaBinary(inputs / NANODA_BINARY_NAME, selection["nanoda_binary_sha256"])
            if "nanoda_binary_sha256" in selection
            else None
        ),
        export_sha256=selection.get("export_sha256"),
    )
    focus = None
    if "focused_checks" in selection:
        focus = inputs / "focused.json"
        focus.write_bytes(hosted._json({"checks": selection["focused_checks"]}))
    retry = header["retry_of"]
    if retry is not None and not hosted._matches(retry, hosted._ID.pattern):
        raise NativeError("Select the predecessor by exact broker run identity")
    return hosted.run(
        request,
        options,
        progress=progress,
        expected_selection=expected,
        retained_export=retained,
        campaign_budget=policy.budget,
        retry_of=destination.parent / retry if retry is not None else None,
        focused_checks=focus,
        keep_for_repair=selection.get("keep_for_repair", False),
        expected_tools=tools,
    )


def _capture_files(result: Path) -> Iterable[tuple[str, Path]]:
    for name in ("intent.json", "receipt.json"):
        p = result / name
        if p.is_file():
            yield name, p
    expected = result.with_name(result.name + ".expected.json")
    if expected.is_file():
        yield "expected.json", expected
    for root in (result / "stage-logs", result / "revisions"):
        if root.is_dir():
            for path in sorted(root.rglob("*")):
                relative = path.relative_to(result)
                if path.is_file() and (
                    "stage-logs" in relative.parts
                    or path.name in {"intent.json", "receipt.json"}
                    or path.name.endswith(".expected.json")
                ):
                    yield relative.as_posix(), path


def _handle(
    policy: Policy,
    uid: int,
    reader: io.BufferedIOBase | IO[bytes],
    writer: io.BufferedIOBase | IO[bytes],
    *,
    on_upload: Callable[[], None] = lambda: None,
) -> None:
    policy.admit(uid)
    header = _receive(reader)
    action = header.get("action")
    expected_fields = {
        "submit": {
            "action",
            "run_id",
            "size",
            "options",
            "selection_sha256",
            "retry_of",
            "retained",
        },
        "recover": {"action", "run_id", "size", "stop", "stage_logs", "repair_snapshot"},
    }
    if (
        type(action) is not str
        or action not in expected_fields
        or set(header) != expected_fields[action]
        or not hosted._matches(header["run_id"], hosted._ID.pattern)
        or type(header["size"]) is not int
        or not 0 <= header["size"] <= policy.input_bytes
    ):
        raise NativeError("Unsupported or oversized broker request")
    # The state root and all result paths belong to the service. Client paths
    # never select a file in the service's filesystem.
    destination = policy.state / header["run_id"]
    if action == "submit" and (destination.exists() or not header["size"]):
        raise NativeError("Broker run identity was already used or lacks inputs. Use recover.")
    with tempfile.TemporaryDirectory(dir=policy.state, prefix=".input-") as temporary:
        inputs = Path(temporary)
        bundle = inputs / "input.tar"
        with bundle.open("xb") as stream:
            _copy(reader, stream, header["size"])
        on_upload()

        def progress(line: str) -> None:
            try:
                _send(writer, {"progress": line})
            except (OSError, ValueError):
                pass  # A lost observer never cancels the worker.

        error = None
        try:
            if action == "submit":
                summary = _submit(policy, header, bundle, inputs, destination, progress)
            else:
                repair = None
                if header["repair_snapshot"] is not None:
                    repair = inputs / "repair"
                    source.extract_snapshot(
                        bundle, repair, expected=modal_worker.snapshot(header["repair_snapshot"])
                    )
                summary = hosted.recover(
                    destination,
                    stop=header["stop"],
                    stage_logs=header["stage_logs"],
                    repair=repair,
                    progress=progress,
                )
        except (OSError, ValueError, KeyError, TypeError, RuntimeError) as failure:
            error, summary = str(failure), None
        for name, path in _capture_files(destination):
            with path.open("rb") as artifact:
                _send(writer, {"file": name, "size": os.fstat(artifact.fileno()).st_size})
                shutil.copyfileobj(artifact, writer, 1024**2)
        _send(writer, {"summary": summary, "error": error})


def _local_result(destination: Path, name: str) -> Path:
    parts = source._path(name)
    if parts == ("expected.json",):
        return destination.with_name(destination.name + ".expected.json")
    if parts in {("intent.json",), ("receipt.json",)} or parts[0] in {"stage-logs", "revisions"}:
        return destination.joinpath(*parts)
    raise NativeError("Unrecognized broker result path")


def _publish_transfer(staged: Path, target: Path) -> None:
    if target.is_symlink():
        raise NativeError(f"Refusing a symbolic link at retained output {target}")
    if target.exists():
        if not target.is_file():
            raise NativeError(f"Expected a regular retained output at {target}")
        if _sha(staged) == _sha(target):
            return
        if target.name == "intent.json":
            before, after = map(hosted._local_control, (target, staged))
            if all(
                before.get(key) == after.get(key) for key in ("run_id", "input_digest", "volume_id")
            ) and (before.get("sandbox_id") in (None, after.get("sandbox_id"))):
                staged.replace(target)
                hosted._sync_directory(target.parent)
                return
        if target.name.endswith(".expected.json"):
            old = hosted._acquisition(target.read_bytes())
            new = hosted._acquisition(staged.read_bytes())
            if old["vm_cleanup"] == "UNKNOWN" and old | {"vm_cleanup": "CONFIRMED"} == new:
                hosted._retain_control(target.with_suffix(".previous.json"), old)
                staged.replace(target)
                hosted._sync_directory(target.parent)
                return
        raise NativeError(f"Retained output conflicts with the broker: {target}")
    os.link(staged, target, follow_symlinks=False)
    hosted._sync_directory(target.parent)


def _call(
    header: dict[str, Any], destination: Path, bundle: Path | None, progress: _PROGRESS
) -> dict[str, Any]:
    try:
        connection = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        with connection:
            endpoint = Path(_DEFAULT_SOCKET)
            parent = endpoint.parent.lstat()
            expected = endpoint.lstat()
            if (
                parent.st_mode & 0o022
                or not stat.S_ISDIR(parent.st_mode)
                or not stat.S_ISSOCK(expected.st_mode)
                or expected.st_uid != parent.st_uid
                or expected.st_uid == os.getuid()
            ):
                raise NativeError("The installed broker endpoint has unexpected ownership")
            connection.connect(str(endpoint))
            if _uid(connection) != expected.st_uid:
                raise NativeError("Broker peer differs from the installed service")
            with connection.makefile("rb") as reader, connection.makefile("wb") as writer:
                _send(
                    writer, {**header, "size": bundle.stat().st_size if bundle is not None else 0}
                )
                if bundle is not None:
                    with bundle.open("rb") as stream:
                        shutil.copyfileobj(stream, writer, 1024**2)
                writer.flush()
                while True:
                    row = _receive(reader)
                    if "progress" in row:
                        if progress is not None:
                            progress(row["progress"])
                    elif "file" in row:
                        target = _local_result(destination, row["file"])
                        target.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
                        with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as staged:
                            temporary = Path(staged.name)
                            try:
                                _copy(reader, staged, row["size"])
                                staged.flush()
                                os.fsync(staged.fileno())
                                _publish_transfer(temporary, target)
                            finally:
                                temporary.unlink(missing_ok=True)
                    elif row.get("error") is not None:
                        raise NativeError(row["error"])
                    else:
                        summary = cast(dict[str, Any], row["summary"])
                        identity = summary.get("run_id")
                        location = destination
                        if identity != header["run_id"] and hosted._matches(
                            identity, hosted._ID.pattern
                        ):
                            location /= f"revisions/{identity}"
                        summary["destination"] = str(location)
                        if "stage_log_acquisition" in summary:
                            retained = Path(summary["stage_log_acquisition"])
                            summary["stage_log_acquisition"] = str(
                                location / "stage-logs" / retained.parent.name / retained.name
                            )
                        return summary
    except KeyboardInterrupt as error:
        raise NativeError(f"Detached from broker. Use formal-code recover {destination}") from error
    except OSError as error:
        raise NativeError(
            f"odProof broker is unavailable or disconnected. Keep {destination}: {error}"
        ) from error


def _encode(path: Path) -> str:
    with path.open("rb") as stream:
        data = stream.read(hosted._CONTROL_BYTES + 1)
    if len(data) > hosted._CONTROL_BYTES:
        raise NativeError("Retained selection exceeds the control record allowance")
    return base64.b64encode(data).decode("ascii")


def submit(
    request: verify.VerificationRequest,
    options: hosted.ModalOptions,
    *,
    progress: _PROGRESS = None,
    retained_export: Path | None = None,
    expected_selection: str | None = None,
    campaign_budget: Path | None = None,
    retry_of: Path | None = None,
    focused_checks: Path | None = None,
    keep_for_repair: bool = False,
) -> dict[str, Any]:
    if campaign_budget is not None:
        raise verify.RequestError("The installed broker owns campaign authority")
    destination = request.destination
    with tempfile.TemporaryDirectory(prefix="odproof-submit-") as directory:
        prepared = Path(directory).resolve() / "prepared"
        if request.export_sha256 is None:
            verify._separate_paths(request)
        intent = hosted.prepare(
            replace(request, destination=prepared),
            options,
            retained_export=retained_export,
            focused_checks=focused_checks,
            keep_for_repair=keep_for_repair,
        )
        if expected_selection is not None and intent["selection_sha256"] != expected_selection:
            raise verify.RequestError(
                "Prepared inputs or allocation differ from the reviewed preview"
            )
        predecessor = (
            hosted._local_control(retry_of / "broker-run.json")["run_id"] if retry_of else None
        )
        retained = (
            {"result": _encode(request.project), "acquisition": _encode(retained_export)}
            if retained_export is not None
            else None
        )
        destination.mkdir(mode=0o700)
        hosted._save(destination / "broker-run.json", {"run_id": intent["run_id"]}, exclusive=True)
        return _call(
            {
                "action": "submit",
                "run_id": intent["run_id"],
                "options": asdict(options),
                "selection_sha256": intent["selection_sha256"],
                "retry_of": predecessor,
                "retained": retained,
            },
            destination,
            prepared / "input.tar",
            progress,
        )


def recover(
    destination: Path,
    *,
    stop: bool = False,
    stage_logs: str | None = None,
    settlement: Path | None = None,
    repair: Path | None = None,
    progress: _PROGRESS = None,
) -> dict[str, Any]:
    if settlement is not None:
        raise verify.RequestError("Only the broker administrator can reconcile billing")
    identity = hosted._local_control(destination / "broker-run.json")["run_id"]
    with tempfile.TemporaryDirectory(prefix="odproof-recover-") as directory:
        bundle, record = None, None
        if repair is not None:
            parent = hosted._local_control(destination / "intent.json")
            auxiliary = tuple(
                parent.get(
                    "auxiliary_files",
                    [
                        row["scratch"]
                        for row in parent.get("focused_checks", ())
                        if "scratch" in row
                    ],
                )
            )
            bundle = Path(directory).resolve() / "candidate.tar"
            record = asdict(
                source.snapshot_project(
                    repair, bundle, configuration=discover(repair), auxiliary_files=auxiliary
                )
            )
        return _call(
            {
                "action": "recover",
                "run_id": identity,
                "stop": stop,
                "stage_logs": stage_logs,
                "repair_snapshot": record,
            },
            destination,
            bundle,
            progress,
        )


def _sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _protected_installation(path: Path, submit_uid: int) -> None:
    for component in (path.resolve(strict=True), *path.resolve(strict=True).parents):
        info = component.stat()
        if info.st_uid in {submit_uid, os.getuid()} or info.st_mode & 0o022:
            raise NativeError(
                f"Broker release path is writable outside the administrator: {component}"
            )


def _check_installation(manifest: dict[str, Any]) -> None:
    wheel = Path(manifest["wheel"])
    package = Path(__file__).resolve().parent
    actual = {
        "python_sha256": _sha(Path(sys.executable)),
        "package": str(package),
        "wheel_sha256": _sha(wheel),
        "sdk": importlib.metadata.version("modal"),
    }
    expected = {key: manifest[key] for key in actual if key != "sdk"}
    expected["sdk"] = hosted._MODAL_SDK_VERSION
    if (
        not sys.flags.isolated
        or os.getuid() != manifest["service_uid"]
        or os.getuid() in {0, manifest["policy"]["submit_uid"]}
        or actual != expected
    ):
        raise NativeError(f"Broker release mismatch. Expected {expected!r}. Observed {actual!r}.")
    for path in (Path(sys.executable), Path(sys.prefix), wheel, package):
        _protected_installation(path, manifest["policy"]["submit_uid"])
    with zipfile.ZipFile(wheel) as archive:
        selected = {
            entry
            for entry in archive.namelist()
            if entry.startswith("formal_code/") and not entry.endswith("/")
        }
        installed = {
            "formal_code/" + path.relative_to(package).as_posix()
            for path in package.rglob("*")
            if path.is_file() and path.suffix != ".pyc"
        }
        if selected != installed or any(
            archive.read(entry) != (package.parent / entry).read_bytes() for entry in selected
        ):
            raise NativeError("Installed verifier payload differs from the reviewed wheel")
        for entry in selected:
            _protected_installation(package.parent / entry, manifest["policy"]["submit_uid"])


def serve() -> None:
    """Administrator entry point. The manifest and service tree must be protected."""
    if len(sys.argv) != 2:
        raise SystemExit("Supply the protected broker manifest")
    path = Path(sys.argv[1])
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or info.st_uid != 0 or info.st_mode & 0o022:
        raise SystemExit("The broker manifest must be a protected administrator-owned file")
    manifest = planning.read_object(path)
    _check_installation(manifest)
    raw = manifest["policy"]
    policy = Policy(**{**raw, "state": Path(raw["state"]), "budget": Path(raw["budget"])})
    state = policy.state.lstat()
    if state.st_uid != os.getuid() or state.st_mode & 0o077 or not stat.S_ISDIR(state.st_mode):
        raise SystemExit("Broker state must be private to the service identity")
    if manifest["socket"] != _DEFAULT_SOCKET or policy.budget.parent != policy.state:
        raise SystemExit("Select the standard socket and a single private campaign ledger")
    budget_info = policy.budget.lstat()
    if (
        not stat.S_ISREG(budget_info.st_mode)
        or budget_info.st_uid != 0
        or budget_info.st_mode & 0o022
    ):
        raise SystemExit("Campaign authority must be a protected administrator-owned file")
    if policy.input_bytes < 1 or policy.retained_bytes < 1:
        raise SystemExit("Select explicit positive input and evidence custody bounds")
    tool_keys = {"tool:" + name for name in verify._TOOL_NAMES} | {"sandbox:bwrap"}
    if set(policy.image_tools) != tool_keys or not all(
        hosted._matches(value, r"[0-9a-f]{64}") for value in policy.image_tools.values()
    ):
        raise SystemExit("Select the full installed checker, Lean and Bubblewrap identity manifest")
    endpoint = Path(_DEFAULT_SOCKET)
    parent = endpoint.parent.lstat()
    if parent.st_uid != os.getuid() or parent.st_mode & 0o022 or not stat.S_ISDIR(parent.st_mode):
        raise SystemExit("The broker socket directory must be protected by the service identity")

    class Handler(socketserver.StreamRequestHandler):
        def handle(self) -> None:
            try:
                self.request.settimeout(60)
                _handle(
                    policy,
                    _uid(self.request),
                    self.rfile,
                    self.wfile,
                    on_upload=lambda: self.request.settimeout(10),
                )
            except (OSError, ValueError, KeyError, TypeError, RuntimeError) as error:
                try:
                    _send(self.wfile, {"summary": None, "error": str(error)})
                except OSError:
                    pass

    os.umask(0o007)
    if endpoint.exists():
        info = endpoint.lstat()
        if not stat.S_ISSOCK(info.st_mode) or info.st_uid != os.getuid():
            raise SystemExit("The previous broker endpoint has unexpected ownership")
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as probe:
            try:
                probe.connect(str(endpoint))
            except ConnectionRefusedError:
                endpoint.unlink()
            else:
                raise SystemExit("The broker is already listening")
    with socketserver.ThreadingUnixStreamServer(str(endpoint), Handler) as server:
        server.serve_forever()


if __name__ == "__main__":
    serve()
