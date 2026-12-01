"""Trusted Modal VM shell around the shared native operation; imports are inert.

No provider SDK or credentials enter the VM. Candidate roles see neither this
supervisor's state nor its Volume. The dedicated parent reaps only its lineage.
"""

from __future__ import annotations

import ctypes
import hashlib
import json
import os
import secrets
import shutil
import stat
import subprocess
import sys
import tarfile
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

from formal_code import focused, source, verify
from formal_code.checkers import NANODA_BINARY_NAME, NanodaBinary
from formal_code.native import Allocation, NativeError, inspect_delegated_root


def write(path: Path, value: object, *, exclusive: bool = False) -> None:
    with path.open("xb" if exclusive else "wb") as stream:
        stream.write(verify._json_bytes(value))
        stream.flush()
        os.fsync(stream.fileno())


def sync_volume() -> None:
    subprocess.run(["/usr/bin/sync", "/evidence"], check=True, timeout=60)


def setup_domain(run_id: str, config: dict[str, object]) -> Path:
    """Prepare only a fresh owned subtree in the selected disposable VM."""
    if sys.platform != "linux":
        raise NativeError("The Modal worker requires a Linux VM")
    root = Path("/sys/fs/cgroup") / ("odproof-" + run_id)
    root.mkdir(mode=0o700)
    for name, value in {
        "cgroup.subtree_control": "+cpu +memory +pids\n",
        "memory.max": str(config["domain_memory_bytes"]) + "\n",
        "memory.swap.max": "0\n",
        "memory.low": str(config["supervisor_reserve_bytes"]) + "\n",
        "pids.max": str(config["domain_processes"]) + "\n",
        "cpu.max": f"{config['cpu_quota_us']} {config['cpu_period_us']}\n",
    }.items():
        (root / name).write_text(value)
    supervisor = root / "supervisor"
    supervisor.mkdir(mode=0o700)
    (supervisor / "memory.low").write_text(str(config["supervisor_reserve_bytes"]) + "\n")
    (supervisor / "pids.max").write_text(str(config["supervisor_processes"]) + "\n")
    (supervisor / "cgroup.procs").write_text(str(os.getpid()) + "\n")
    return root


class Checkpoint:
    """Copy completed immutable files, verifying bytes, then commit Volume v2.

    No candidate is running at this boundary. Only this fresh run's namespace
    is written; symbolic links are retained as data, never traversed by copying.
    """

    def __init__(
        self, root: Path, evidence_root: Path | None = None, *, focused_only: bool = False
    ):
        self.root = root
        self.evidence_root = evidence_root if evidence_root is not None else Path("/evidence")
        self.focused_only = focused_only
        self.seen: dict[str, tuple[int, int, int]] = {}
        self.include_work = True

    def __call__(self) -> None:
        start = self.root / "result" if self.focused_only else self.root
        for directory, directories, files in os.walk(start, followlinks=False):
            parent = Path(directory)
            relative = parent.relative_to(self.root)
            if not self.include_work and relative == Path("result") and "work" in directories:
                directories.remove("work")
            if self.focused_only:
                # Scratch and package state are execution inputs, not retained stage evidence.
                directories[:] = [
                    name
                    for name in directories
                    if name not in {"scratch", "cache", "lake", "candidate"}
                ]
            target = self.evidence_root / "context" / relative
            target.mkdir(parents=True, exist_ok=True, mode=0o700)
            for name in list(directories):
                if (parent / name).is_symlink():
                    directories.remove(name)
                    files.append(name)
            for name in files:
                path, destination = parent / name, target / name
                value = path.lstat()
                identity = (value.st_size, value.st_mtime_ns, value.st_mode)
                key = str(path.relative_to(self.root))
                if self.seen.get(key) == identity:
                    continue
                if stat.S_ISLNK(value.st_mode):
                    if destination.is_symlink():
                        destination.unlink()
                    elif destination.exists():
                        raise NativeError("Checkpoint link collides with a retained regular file")
                    destination.symlink_to(os.readlink(path))
                elif stat.S_ISREG(value.st_mode):
                    if destination.is_symlink():
                        raise NativeError("Checkpoint regular file collides with a retained link")
                    temporary = target / (".odproof-checkpoint-" + secrets.token_hex(16))
                    with path.open("rb") as original, temporary.open("xb") as copied:
                        shutil.copyfileobj(original, copied, 1024**2)
                        copied.flush()
                        os.fsync(copied.fileno())
                    if verify._digest(temporary) != verify._digest(path):
                        raise NativeError(
                            "Checkpoint bytes differ from the completed producer input"
                        )
                    os.replace(temporary, destination)
                else:
                    raise NativeError("Checkpoint contains an unsupported special file")
                self.seen[key] = identity
        sync_volume()


def snapshot(value: dict[str, Any]) -> source.SourceSnapshot:
    rows = value["files"]
    return source.SourceSnapshot(
        archive_sha256=value["archive_sha256"],
        files=tuple(source.SourceFile(**row) for row in rows),
        metadata_sha256=tuple((row[0], row[1]) for row in value["metadata_sha256"]),
    )


def _extract_environment(archive_path: Path, digest: str, destination: Path) -> Path:
    """Bind and unpack an operator-selected trusted archive outside evidence scratch."""
    if verify._digest(archive_path) != digest:
        raise NativeError("Prepared environment archive differs from the selected SHA-256")
    destination.mkdir(mode=0o700)

    def checked_member(member: tarfile.TarInfo, path: str) -> tarfile.TarInfo | None:
        if not (member.isdir() or member.isfile() or member.issym()):
            raise NativeError("Prepared environment archive contains a hard link or special file")
        return tarfile.data_filter(member, path)

    with subprocess.Popen(
        ["/usr/bin/zstd", "-dc", "--", str(archive_path)],
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
    ) as decoder:
        assert decoder.stdout is not None
        with tarfile.open(fileobj=decoder.stdout, mode="r|") as archive:
            archive.extractall(destination, filter=checked_member)
        while decoder.stdout.read(1024**2):
            pass
        if decoder.wait() != 0:
            raise NativeError("Prepared environment archive decompression failed")
    entries = list(destination.iterdir())
    if len(entries) != 1 or entries[0].is_symlink() or not entries[0].is_dir():
        raise NativeError("Prepared environment archive must have one top-level directory")
    return entries[0]


def execute(root: Path) -> int:
    wire = json.loads((root / "wire.json").read_bytes())
    run_id = wire["run_id"]
    evidence_root = Path(wire.get("evidence_root", "/evidence"))
    selected_checks = wire["selection"].get("focused_checks")
    receipt: dict[str, Any] = {
        "kind": focused.RECEIPT_KIND if selected_checks else "MODAL_NATIVE_RECEIPT_V1",
        "run_id": run_id,
        "input_digest": wire["input_digest"],
        "native": None,
        "remote_validation": "INCOMPLETE",
        "errors": [],
        "consumer_acceptance": "NOT_ASSERTED",
    }
    if selected_checks:
        receipt["focused"] = None
    if wire.get("dispatch_nonce") is not None:
        receipt["dispatch_nonce"] = wire["dispatch_nonce"]
    checkpoint = Checkpoint(root, evidence_root, focused_only=bool(selected_checks))

    def send_progress(line: str) -> None:
        try:
            print(line, flush=True)
        except (OSError, ValueError):
            pass  # Progress delivery is outside the result contract.

    work_deadline = wire.get("work_deadline_unix")
    monotonic_deadline = wire.get("work_deadline_monotonic")

    def remaining() -> float:
        return min(float(work_deadline) - time.time(), float(monotonic_deadline) - time.monotonic())

    try:
        for role in ("candidate", "reference"):
            if wire.get(role + "_snapshot") is not None:
                source.extract_snapshot(
                    root / (role + ".tar"),
                    root / role,
                    expected=snapshot(wire[role + "_snapshot"]),
                )
        selection = wire["selection"]
        allocation = Allocation(**selection["allocation"])
        group = Path(wire["cgroup_root"])
        inspect_delegated_root(group, allocation)
        environment = Path(selection["environment"]) if selection["environment"] else None
        if selection.get("environment_archive") is not None:
            archive_selection = selection["environment_archive"]
            digest = archive_selection.partition("@")[2]
            environment = _extract_environment(
                Path("/evidence")
                / f"environment-{wire.get('environment_input_digest', wire['input_digest'])}.tar.zst",
                digest,
                root.with_name(run_id + "-prepared-environment"),
            )
        nanoda = (
            NanodaBinary(root / NANODA_BINARY_NAME, selection["nanoda_binary_sha256"])
            if "nanoda_binary_sha256" in selection
            else None
        )
        export_digest = selection.get("export_sha256")
        retained_export = selection.get("retained_export")
        export_path = (
            root / verify._FROZEN_EXPORT_NAME
            if retained_export is None
            else Path("/evidence") / verify._modal_staged_export_name(wire["input_digest"])
        )
        request = verify.VerificationRequest(
            project=export_path if export_digest is not None else root / "candidate",
            export_sha256=export_digest,
            destination=root / "result",
            allocation=allocation,
            inspector_bytes=selection["inspector_bytes"],
            targets=tuple(selection["targets"]),
            protected_definitions=tuple(selection["protected_definitions"]),
            axiom_free_controls=tuple(selection["axiom_free_controls"]),
            dependency_protected_definitions=tuple(selection["dependency_protected_definitions"]),
            reference=root / "reference" if wire["reference_snapshot"] is not None else None,
            independent_reference_layout=selection.get("independent_reference_layout", False),
            claims=root / "claim-inputs/plan.json" if selection["claims"] else None,
            environment=environment,
            auxiliary_files=tuple(selection["auxiliary_files"]),
            cgroup_root=group,
            run_id=run_id,
            nanoda_binary=nanoda,
        )
        prepared: verify.VerificationPreparation | verify.FrozenExport
        if export_digest is not None:
            if wire["candidate_snapshot"] is not None or wire["reference_snapshot"] is not None:
                raise NativeError("A frozen-export transport cannot hold source selections")
            bundled_export = wire["files"].get(verify._FROZEN_EXPORT_NAME)
            if (retained_export is None and bundled_export != export_digest) or (
                retained_export is not None
                and (
                    bundled_export is not None
                    or retained_export["bytes"] != selection["export_bytes"]
                )
            ):
                raise NativeError("Invalid frozen export transport selection")
            prepared = verify._prepare_frozen_export(
                request, expected_bytes=selection["export_bytes"]
            )
        else:
            prepared = verify.prepare_verification(request)
            if prepared.snapshot.archive_sha256 != wire["candidate_snapshot"]["archive_sha256"]:
                raise NativeError(
                    "Remote source preparation differs from the independent client snapshot"
                )
            if (
                prepared.reference_snapshot.archive_sha256
                != (wire["reference_snapshot"] or wire["candidate_snapshot"])["archive_sha256"]
            ):
                raise NativeError(
                    "Remote reference preparation differs from the independent client snapshot"
                )

        for name, expected in wire.get("expected_tools", {}).items():
            if prepared.implementation.get(name) != expected:
                raise NativeError(
                    f"Installed worker tool differs from the approved identity: {name}"
                )

        if selected_checks:
            if isinstance(prepared, verify.FrozenExport):
                raise NativeError("Focused checks require a prepared project")
            observed = focused.execute(
                prepared,
                selected_checks,
                checkpoint=checkpoint,
                progress=send_progress,
                work_time_remaining=remaining if work_deadline is not None else None,
                retained_offset=wire.get("retained_offset", 0),
            )
            output = root / "result/result.json"
            write(output, observed, exclusive=True)
            retained = sum(
                path.stat().st_size for path in (root / "result").rglob("*") if path.is_file()
            ) + wire.get("retained_offset", 0)
            if retained > allocation.storage_bytes:
                raise NativeError("Selected cumulative focused retained storage exhausted")
            receipt["focused"] = {
                **{
                    key: value
                    for key, value in observed.items()
                    if key not in {"stages", "kind", "retained_bytes"}
                },
                "retained_bytes": retained,
                "result_sha256": verify._digest(output),
                "predecessor": wire.get("predecessor"),
            }
            if observed["cleanup"] != "CONFIRMED":
                checkpoint.include_work = False
                raise NativeError("Focused stage cleanup could not be confirmed")
            receipt["remote_validation"] = "VERIFIED"
        else:
            _strict_result(
                root,
                prepared,
                receipt,
                checkpoint,
                send_progress,
                remaining if work_deadline is not None else None,
            )
    except Exception as error:
        checkpoint.include_work = False
        receipt["errors"] = [f"{type(error).__name__}: {error}"]
        write(root / "observed.json", receipt)
    try:
        checkpoint()
        write(evidence_root / "receipt.json", receipt, exclusive=True)
        sync_volume()
        marker = {
            "run_id": run_id,
            "input_digest": wire["input_digest"],
            "receipt_sha256": verify._digest(evidence_root / "receipt.json"),
        }
        write(evidence_root / "complete.json", marker, exclusive=True)
        sync_volume()
    except Exception as error:
        send_progress(json.dumps({"publication_error": str(error), "observed": receipt}))
        return 3
    if not selected_checks:
        send_progress(
            json.dumps(
                {
                    "remote_validation": receipt["remote_validation"],
                    "native": receipt["native"],
                }
            )
        )
    return 0 if receipt["remote_validation"] == "VERIFIED" else 3


def _strict_result(
    root: Path,
    prepared: verify.VerificationPreparation | verify.FrozenExport,
    receipt: dict[str, Any],
    checkpoint: Checkpoint,
    progress: Callable[[str], None],
    remaining: Callable[[], float] | None,
) -> None:
    expected_request = verify._json_bytes(verify._request_document(prepared))
    write(root / "expected-request.json", verify._request_document(prepared), exclusive=True)
    checkpoint()
    result = verify.execute_prepared(
        prepared,
        checkpoint=checkpoint,
        progress=progress,
        work_time_remaining=remaining,
    )
    receipt["native"] = {
        "verification": result.outcome.verification.value,
        "comparison": result.outcome.comparison.value,
        "cleanup": result.outcome.cleanup.value,
        "overall": result.outcome.overall.value,
        "reason": result.outcome.reason,
        "claim_disposition": result.document.get("claim_disposition"),
        "exit_code": result.exit_code,
        "request_sha256": hashlib.sha256(expected_request).hexdigest(),
        "result_sha256": verify._digest(root / "result/result.json"),
        "checker_outcomes": result.checker_outcomes(),
        **({"scope": result.document["scope"]} if "scope" in result.document else {}),
    }
    write(root / "observed.json", receipt)
    if result.outcome.cleanup.value != "CONFIRMED":
        checkpoint.include_work = False
        raise NativeError(
            "Unconfirmed native cleanup; committed diagnostics exclude active work trees"
        )
    checkpoint()
    inspected = verify.inspect_retained(root / "result", expected_request=expected_request)
    if inspected.document != result.document:
        raise NativeError("Independent retained native inspection disagrees")
    receipt["remote_validation"] = "VERIFIED"
    receipt["published_claim_assessment_sha256"] = result.document.get(
        "published_claim_assessment_sha256"
    )


def main(
    root: Path,
    *,
    work_deadline: float | None = None,
    work_seconds: int | None = None,
    repair: dict[str, Any] | None = None,
) -> int:
    """Only invoked by the authenticated bootstrap in the selected Modal VM."""
    wire = json.loads((root / "wire.json").read_bytes())
    if work_deadline is not None and work_seconds is not None:
        wire["work_deadline_unix"] = work_deadline
        wire["work_deadline_monotonic"] = time.monotonic() + work_seconds
    if sys.platform != "linux" or not Path("/evidence").is_dir():
        raise NativeError("Owned Linux VM and selected evidence mount are required")
    evidence_root = Path("/evidence")
    if repair is not None:
        if not wire["selection"].get("focused_checks"):
            raise NativeError("A same-VM repair requires the focused operation")
        evidence_root = evidence_root / ("repair-" + wire["run_id"])
        evidence_root.mkdir(mode=0o700)
        wire["evidence_root"] = str(evidence_root)
        wire.update(repair)
    write(
        evidence_root / "claimed.json",
        {
            "run_id": wire["run_id"],
            "input_digest": wire["input_digest"],
        },
        exclusive=True,
    )
    sync_volume()
    domain = setup_domain(wire["run_id"], wire["host"])
    wire["cgroup_root"] = str(domain)
    write(root / "wire.json", wire)
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(36, 1, 0, 0, 0) != 0:
        raise OSError(ctypes.get_errno(), "Cannot establish the dedicated subreaper")
    command = [
        sys.executable,
        "-I",
        "-B",
        "-c",
        "import sys; from pathlib import Path; sys.path.insert(0,sys.argv[1]); "
        "from formal_code.modal_worker import execute; raise SystemExit(execute(Path(sys.argv[2])))",
        str(root / "runtime"),
        str(root),
    ]
    child = subprocess.Popen(command, stdin=subprocess.DEVNULL)
    code = None
    while True:
        try:
            pid, status = os.waitpid(-1, 0)
        except ChildProcessError:
            break
        if pid == child.pid:
            code = os.waitstatus_to_exitcode(status)
            child.returncode = code
    return 125 if code is None else code
