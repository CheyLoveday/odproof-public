"""One ordinary verification command; internal stages are not user subcommands."""

from __future__ import annotations

import argparse
import json
import secrets
import signal
import sys
import threading
from collections.abc import Callable, Sequence
from pathlib import Path
from types import FrameType
from typing import Any, cast

from formal_code import report
from formal_code.checkers import CheckerError, NanodaBinary
from formal_code.claim_json import ClaimError
from formal_code.config import UnsupportedConfiguration
from formal_code.environment import EnvironmentError
from formal_code.host import inspect_host
from formal_code.native import Allocation, NativeError
from formal_code.planning import read_object
from formal_code.progress import ProgressReporter
from formal_code.source import SnapshotError
from formal_code.verify import (
    RequestError,
    VerificationRequest,
    VerificationResult,
    inspect_retained,
    verify_project,
)

MiB = 1024**2
GiB = 1024**3

# The example allocations belong to the read-only doctor.
_NATIVE_LIMITS = (
    ("--memory-bytes", int, 8 * GiB),
    ("--supervisor-reserve-bytes", int, GiB),
    ("--processes", int, 256),
    ("--cpu-quota-us", int, 200_000),
    ("--cpu-period-us", int, 100_000),
    ("--wall-seconds", float, 3600.0),
    ("--log-bytes", int, 64 * MiB),
    ("--storage-bytes", int, 4 * GiB),
)
_INSPECTOR_LIMIT = "--inspector-bytes"
_MODAL_LIMITS = (
    ("--modal-timeout", "timeout_seconds", int),
    ("--modal-cpu-request", "cpu_request", float),
    ("--modal-cpu-limit", "cpu_limit", float),
    ("--modal-memory-request-mib", "memory_request_mib", int),
    ("--modal-memory-limit-mib", "memory_limit_mib", int),
    ("--modal-domain-memory-bytes", "domain_memory_bytes", int),
    ("--modal-domain-processes", "domain_processes", int),
    ("--modal-supervisor-processes", "supervisor_processes", int),
)


def _resource_value(args: argparse.Namespace, flag: str) -> int | float | None:
    value: int | float | None = getattr(args, flag[2:].replace("-", "_"))
    return value


def _require_resource_selection(args: argparse.Namespace) -> None:
    flags = [flag for flag, _, _ in _NATIVE_LIMITS] + [_INSPECTOR_LIMIT]
    if args.modal:
        flags.extend(flag for flag, _, _ in _MODAL_LIMITS)
    missing = [flag for flag in flags if _resource_value(args, flag) is None]
    if missing:
        raise RequestError(
            "Select a complete finite resource allocation. Supply " + ", ".join(missing)
        )


def _allocation(args: argparse.Namespace) -> Allocation:
    return Allocation(
        memory_bytes=args.memory_bytes,
        supervisor_reserve_bytes=args.supervisor_reserve_bytes,
        processes=args.processes,
        cpu_quota_us=args.cpu_quota_us,
        cpu_period_us=args.cpu_period_us,
        wall_seconds=args.wall_seconds,
        log_bytes=args.log_bytes,
        storage_bytes=args.storage_bytes,
    )


def _allocation_arguments(command: argparse.ArgumentParser, *, diagnostic: bool = False) -> None:
    resources = command.add_argument_group("finite native allocation")
    for flag, parse, example in _NATIVE_LIMITS:
        resources.add_argument(flag, type=parse, default=example if diagnostic else None)


def _apply_allocation_profile(args: argparse.Namespace) -> None:
    if args.allocation_profile is None:
        return
    fields = {flag[2:]: parse for flag, parse, _ in _NATIVE_LIMITS}
    fields[_INSPECTOR_LIMIT[2:]] = int
    if args.modal:
        fields.update({flag[2:]: parse for flag, _, parse in _MODAL_LIMITS})
    profile = read_object(args.allocation_profile)
    if "kind" in profile:
        if (
            set(profile) != {"kind", "allocation"}
            or profile["kind"] != "ODPROOF_ALLOCATION_V1"
            or type(profile["allocation"]) is not dict
        ):
            raise RequestError("Select a supported versioned allocation profile")
        profile = profile["allocation"]
    for key, value in profile.items():
        parse = fields.get(key)
        if parse is None or (type(value) is not int and (parse is int or type(value) is not float)):
            raise RequestError(f"Unknown or invalid allocation profile field: {key}")
        attribute = key.replace("-", "_")
        if getattr(args, attribute) is None:
            setattr(args, attribute, value)


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="odproof" if Path(sys.argv[0]).name == "odproof" else "formal-code",
        description="odProof source-bound Lean verification with six independent checkers.",
    )
    commands = parser.add_subparsers(dest="command", required=True)
    verify = commands.add_parser(
        "verify",
        help="prepare, check, assess and publish one reviewed Lean project",
        description=(
            "Run the complete native verification operation. Candidate/reference execution "
            "requires a prepared delegated cgroup with an independent supervisor reserve."
        ),
    )
    verify.add_argument(
        "project",
        type=Path,
        help="candidate Lake project, frozen NDJSON or original Modal result JSON",
    )
    verify.add_argument("--export-sha256", help="check these pinned NDJSON bytes without a build")
    verify.add_argument("destination", type=Path, help="new private result directory")
    verify.add_argument("--reference", type=Path, help="independently reviewed reference project")
    verify.add_argument(
        "--independent-reference-layout",
        action="store_true",
        help="use the reference's separately selected module and declaration inventory",
    )
    verify.add_argument("--claims", type=Path, help="independently reviewed ClaimPlan JSON")
    verify.add_argument("--environment", type=Path, help="prepared frozen dependency environment")
    progress = verify.add_mutually_exclusive_group()
    progress.add_argument(
        "--progress", action="store_true", help="show live stage progress on stderr"
    )
    progress.add_argument(
        "--progress-json", action="store_true", help="emit live progress JSON on stderr"
    )
    verify.add_argument(
        "--nanoda-binary",
        metavar="PATH@SHA256",
        help="explicit trusted Linux x86-64 Nanoda binary with pinned SHA-256",
    )
    verify.add_argument(
        "--target", action="append", default=[], help="selected theorem (repeatable)"
    )
    verify.add_argument(
        "--protected-definition",
        action="append",
        default=[],
        help="selected definition whose exact type/body is protected (repeatable)",
    )
    verify.add_argument(
        "--dependency-protected-definition",
        action="append",
        default=[],
        help="reviewed dependency-owned protected definition (repeatable)",
    )
    verify.add_argument(
        "--axiom-free-control",
        action="append",
        default=[],
        help="selected target requiring no axioms (repeatable)",
    )
    verify.add_argument(
        "--auxiliary-file",
        action="append",
        default=[],
        help="additional reviewed source input to bind (repeatable)",
    )
    verify.add_argument("--run-id", help="explicit fresh 128-bit run identity in hexadecimal")
    verify.add_argument(
        "--cgroup-root",
        type=Path,
        help="independently prepared delegated cgroup root (normally discovered)",
    )
    _allocation_arguments(verify)
    verify.add_argument(_INSPECTOR_LIMIT, type=int)
    verify.add_argument("--allocation-profile", type=Path, help="reuse operator-selected limits")
    modal = verify.add_argument_group("explicit Modal VM execution")
    modal.add_argument("--modal", action="store_true", help="run the shared verifier on Modal")
    modal.add_argument("--check-only", action="store_true", help="preview preparation offline")
    modal.add_argument("--reviewed-preview", type=Path, help="match a saved check-only selection")
    modal.add_argument("--sizing-from", type=Path, help="summarize saved JSON progress in preview")
    modal.add_argument("--modal-rates", type=Path, help="compute hourly rate inputs for preview")
    modal.add_argument("--focused-checks", type=Path, help="run a reviewed focused-check selection")
    modal.add_argument(
        "--keep-for-repair",
        action="store_true",
        help="leave a failed focused VM available until its original lease expires",
    )
    modal.add_argument(
        "--campaign-budget",
        type=Path,
        help="approved local campaign policy (required for a Modal submission)",
    )
    modal.add_argument(
        "--retry-of", type=Path, help="identify the terminal predecessor of a fresh attempt"
    )
    modal.add_argument("--modal-app", help="existing selected Modal app")
    modal.add_argument(
        "--modal-image", help="existing trusted im- image ID; never build implicitly"
    )
    modal.add_argument(
        "--modal-volume", help="selected Volume v2 name or id:vo-… for durable per-run evidence"
    )
    modal.add_argument(
        "--modal-retained-export",
        type=Path,
        metavar="ACQUISITION.json",
        help="reuse the selected original export from its Modal Volume",
    )
    modal.add_argument(
        "--modal-environment",
        metavar="PREFIX@SHA256",
        help="digest-pinned prepared dependency archive in the selected Volume",
    )
    modal.add_argument(
        "--create-modal-volume", action="store_true", help="create the selected Volume if missing"
    )
    modal_limits = verify.add_argument_group("finite Modal allocation (required with --modal)")
    for flag, _, parse in _MODAL_LIMITS:
        modal_limits.add_argument(flag, type=parse)
    doctor = commands.add_parser(
        "doctor",
        help="inspect this host's Linux prerequisites without changing it or running proofs",
        description=(
            "Read-only installation/delegation diagnosis for local Linux, a Linux VM or a Modal VM. "
            "Does not provision, launch tools, access providers or establish native qualification."
        ),
    )
    doctor.add_argument("--cgroup-root", type=Path, help="independently prepared delegated root")
    _allocation_arguments(doctor, diagnostic=True)
    inspect = commands.add_parser(
        "inspect",
        help="revalidate an exact retained result without starting a new run",
        description=(
            "Revalidate actual retained artifacts against an independently held expected "
            "request. This does not execute Lean or repeat production."
        ),
    )
    inspect.add_argument("destination", type=Path, help="completed result directory")
    inspect.add_argument(
        "--request",
        type=Path,
        required=True,
        help="independently held copy of the expected request JSON",
    )
    recover = commands.add_parser(
        "recover", help="collect an exact Modal run or dispatch a reviewed same-VM repair"
    )
    recover.add_argument("destination", type=Path, help="existing local Modal intent directory")
    recover.add_argument("--stage-logs", help="collect a committed native stage's exact logs")
    recover.add_argument(
        "--progress-json", action="store_true", help="emit repair progress on stderr"
    )
    recover.add_argument(
        "--repair", type=Path, help="dispatch a reviewed source revision on the original live VM"
    )
    recover.add_argument(
        "--settle-usage", type=Path, help="record final attributable campaign usage"
    )
    recover.add_argument(
        "--stop", action="store_true", help="stop this exact owned VM without rerunning it"
    )
    for command in (verify, inspect, recover):
        command.add_argument(
            "--paper-coverage", type=Path, help="source-bound paper title and declared gaps JSON"
        )
    return parser


def _native_verify(
    request: VerificationRequest, *, progress: Callable[[str], None] | None
) -> VerificationResult:
    if threading.current_thread() is not threading.main_thread():
        return verify_project(request, progress=progress)
    cancelled = False

    def mark_cancelled(_signum: int, _frame: FrameType | None) -> None:
        nonlocal cancelled
        cancelled = True

    previous = signal.signal(signal.SIGINT, mark_cancelled)
    try:
        return verify_project(request, progress=progress, cancel_requested=lambda: cancelled)
    finally:
        signal.signal(signal.SIGINT, previous)


def main(argv: Sequence[str] | None = None) -> int:
    parser = _parser()
    args = parser.parse_args(argv)
    reporter = None
    try:
        notes = (
            report.read_paper_coverage(args.paper_coverage)
            if getattr(args, "paper_coverage", None) is not None
            else None
        )
        if args.command == "recover":
            if (args.destination / "broker-run.json").exists():
                from formal_code.broker import recover
            else:
                from formal_code.modal_run import recover

            summary = recover(
                args.destination,
                stop=args.stop,
                stage_logs=args.stage_logs,
                settlement=args.settle_usage,
                repair=args.repair,
                progress=(lambda line: print(line, file=sys.stderr, flush=True))
                if args.progress_json
                else None,
            )
            report.include_paper_notes(summary, notes)
            print(json.dumps(summary, sort_keys=True, separators=(",", ":")))
            return int(summary["exit_code"])
        if args.command == "doctor":
            diagnostic = inspect_host(_allocation(args), cgroup_root=args.cgroup_root)
            print(json.dumps(diagnostic, sort_keys=True, separators=(",", ":")))
            return 0 if diagnostic["status"] == "PREREQUISITES_OBSERVED" else 3
        if args.command == "inspect":
            expected = args.request.read_bytes()
            decoded = json.loads(expected)
            if type(decoded) is dict and decoded.get("kind") == "MODAL_NATIVE_ACQUISITION_V1":
                from formal_code.modal_run import inspect as inspect_modal

                summary = inspect_modal(args.destination, expected_request=expected)
                report.include_paper_notes(summary, notes)
                print(json.dumps(summary, sort_keys=True, separators=(",", ":")))
                return int(summary["exit_code"])
            del decoded
            result = inspect_retained(args.destination, expected_request=expected)
        else:
            _apply_allocation_profile(args)
            if args.modal and args.wall_seconds is None:
                args.wall_seconds = args.modal_timeout
            _require_resource_selection(args)
            if not args.modal and (
                any(
                    (
                        args.modal_app,
                        args.modal_image,
                        args.modal_volume,
                        args.create_modal_volume,
                        args.modal_environment,
                        args.modal_retained_export,
                        args.check_only,
                        args.reviewed_preview,
                        args.sizing_from,
                        args.modal_rates,
                        args.focused_checks,
                        args.keep_for_repair,
                        args.campaign_budget,
                        args.retry_of,
                    )
                )
                or any(_resource_value(args, flag) is not None for flag, _, _ in _MODAL_LIMITS)
            ):
                raise RequestError("Select --modal to authorize the specified provider operation")
            if args.check_only and args.reviewed_preview is not None:
                raise RequestError("Use --reviewed-preview on submission")
            if args.check_only and args.retry_of is not None:
                raise RequestError("Select the predecessor on submission")
            if args.keep_for_repair and args.focused_checks is None:
                raise RequestError("Select --keep-for-repair with --focused-checks")
            if not args.check_only and (
                args.sizing_from is not None or args.modal_rates is not None
            ):
                raise RequestError("Use --sizing-from and --modal-rates with --check-only")
            run_id = secrets.token_hex(16) if args.run_id is None else args.run_id
            request = VerificationRequest(
                project=args.project,
                destination=args.destination,
                export_sha256=args.export_sha256,
                allocation=_allocation(args),
                inspector_bytes=args.inspector_bytes,
                targets=tuple(args.target),
                protected_definitions=tuple(args.protected_definition),
                axiom_free_controls=tuple(args.axiom_free_control),
                dependency_protected_definitions=tuple(args.dependency_protected_definition),
                reference=args.reference,
                independent_reference_layout=args.independent_reference_layout,
                claims=args.claims,
                environment=args.environment,
                auxiliary_files=tuple(args.auxiliary_file),
                cgroup_root=args.cgroup_root,
                run_id=run_id,
                nanoda_binary=(
                    NanodaBinary.parse(args.nanoda_binary)
                    if args.nanoda_binary is not None
                    else None
                ),
            )
            if not 1 <= request.inspector_bytes <= min(GiB, request.allocation.storage_bytes):
                raise RequestError(
                    "Inspector capacity must fit its protocol and retained-storage selection"
                )
            modal_options = None
            if args.modal:
                from formal_code.modal_run import ModalOptions

                modal_options = ModalOptions(
                    app=args.modal_app,
                    image=args.modal_image,
                    volume=args.modal_volume,
                    create_volume=args.create_modal_volume,
                    environment_archive=args.modal_environment,
                    **{
                        field: getattr(args, flag[2:].replace("-", "_"))
                        for flag, field, _ in _MODAL_LIMITS
                    },
                )
            if args.check_only and modal_options is not None:
                from formal_code.modal_run import preview

                summary = preview(
                    request,
                    modal_options,
                    retained_export=args.modal_retained_export,
                    sample_path=args.sizing_from,
                    rates_path=args.modal_rates,
                    focused_checks=args.focused_checks,
                    campaign_budget=args.campaign_budget,
                    keep_for_repair=args.keep_for_repair,
                )
                print(json.dumps(summary, sort_keys=True, separators=(",", ":")))
                return 0
            reporter = ProgressReporter(
                run_id,
                request.allocation,
                request.inspector_bytes,
                modal_options,
                verbose=args.progress,
                json_output=args.progress_json,
            )
            reporter.selection()
            if modal_options is not None:
                from formal_code.modal_run import run as run_modal

                expected = None
                if args.reviewed_preview is not None:
                    reviewed = read_object(args.reviewed_preview)
                    expected = reviewed.get("selection_sha256")
                    if (
                        reviewed.get("operation") != "modal-preview"
                        or type(expected) is not str
                        or len(expected) != 64
                        or any(char not in "0123456789abcdef" for char in expected)
                    ):
                        raise RequestError(
                            "Select an odProof preview with a valid selection digest"
                        )
                summary = run_modal(
                    request,
                    modal_options,
                    progress=reporter.event,
                    retained_export=args.modal_retained_export,
                    expected_selection=expected,
                    campaign_budget=args.campaign_budget,
                    retry_of=args.retry_of,
                    focused_checks=args.focused_checks,
                    keep_for_repair=args.keep_for_repair,
                )
                summary["resource_selection"] = reporter.resources
                report.include_paper_notes(summary, notes)
                print(json.dumps(summary, sort_keys=True, separators=(",", ":")))
                return int(summary["exit_code"])
            result = _native_verify(request, progress=reporter.event)
    except KeyboardInterrupt:
        print("INCOMPLETE: operator interrupted the controller", file=sys.stderr)
        return 3
    except (
        RequestError,
        EnvironmentError,
        UnsupportedConfiguration,
        CheckerError,
        SnapshotError,
        ClaimError,
    ) as error:
        if args.command in {"inspect", "recover"}:
            print(f"INCOMPLETE: {type(error).__name__}: {error}", file=sys.stderr)
            return 3
        print(f"REQUEST_ERROR: {error}", file=sys.stderr)
        return 2
    except (NativeError, OSError, ValueError) as error:
        print(f"INCOMPLETE: {type(error).__name__}: {error}", file=sys.stderr)
        return 3
    summary = {
        "operation": args.command,
        "run_id": result.run_id,
        "destination": str(result.destination),
        "verification": result.outcome.verification.value,
        "comparison": result.outcome.comparison.value,
        "cleanup": result.outcome.cleanup.value,
        "overall": result.outcome.overall.value,
        "reason": result.outcome.reason,
        "claim_disposition": result.document.get("claim_disposition"),
        "consumer_acceptance": "NOT_ASSERTED",
        **({"scope": result.document["scope"]} if "scope" in result.document else {}),
        "exit_code": result.exit_code,
    }
    if reporter is not None:
        summary["resource_selection"] = reporter.resources
    selected = cast(dict[str, Any], result.request_document or {})
    summary["checker_outcomes"] = result.checker_outcomes()
    coverage = report.paper_coverage(
        selected,
        source_digest=selected.get("source_archive_sha256"),
        source_files=selected.get("source_manifest"),
        claim_plan=result.claim_plan.to_dict() if result.claim_plan is not None else None,
    )
    summary.update(report.run_report(summary, coverage))
    report.include_paper_notes(summary, notes)
    print(json.dumps(summary, sort_keys=True, separators=(",", ":")))
    return result.exit_code


if __name__ == "__main__":
    raise SystemExit(main())
