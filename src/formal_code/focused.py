"""Selected build and typed-scratch observations through the native role runner."""

from __future__ import annotations

import json
import re
import shutil
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import Any

from formal_code import verify
from formal_code.native import Mount, NativeError, ProcessResult, inspect_delegated_root

SCOPE = "FOCUSED_CHECKS"
RESULT_KIND = "NATIVE_FOCUSED_RESULT_V1"
RECEIPT_KIND = "MODAL_FOCUSED_RECEIPT_V1"


def _readback(stdout: Path, expected: dict[str, list[str]]) -> dict[str, list[str]]:
    observed: dict[str, list[str]] = {}
    with stdout.open("rb") as stream:
        for line in stream:
            row = json.loads(line)
            if (
                type(row) is not dict
                or set(row) != {"root", "axioms"}
                or type(row["root"]) is not str
                or row["root"] not in expected
                or row["root"] in observed
                or type(row["axioms"]) is not list
                or any(type(name) is not str for name in row["axioms"])
                or len(set(row["axioms"])) != len(row["axioms"])
            ):
                raise NativeError("Unexpected or duplicate focused axiom readback")
            observed[row["root"]] = sorted(row["axioms"])
    if observed.keys() != expected.keys():
        raise NativeError("Focused axiom readback is missing requested declarations")
    return observed


def _diagnostic(directory: Path) -> str:
    first = ""
    for name in ("stderr.bin", "stdout.bin"):
        with (directory / name).open("rb") as stream:
            for raw in iter(lambda: stream.readline(4096), b""):
                line = raw.decode("utf-8", errors="replace").strip()
                first = first or line
                if line == "error: build failed":
                    continue
                if re.search(r"\berror(?:\([^)]*\))?:", line) or line.startswith(
                    ("Unknown declaration:", "Declaration statement ")
                ):
                    return line[:400]
    return first[:400]


def _merge_libraries(sources: list[Path], destination: Path) -> None:
    # Lean chooses a search-path entry for the whole namespace root.
    for source in sources:
        for path in source.rglob("*"):
            if not path.is_file() or not path.name.endswith(
                (".olean", ".olean.private", ".olean.server", ".ir")
            ):
                continue
            target = destination / path.relative_to(source)
            if target.exists():
                if verify._digest(target) != verify._digest(path):
                    raise NativeError(f"Selected builds disagree on {path.relative_to(source)}")
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, target)


def execute(
    prepared: verify.VerificationPreparation,
    checks: list[dict[str, Any]],
    *,
    checkpoint: Callable[[], None],
    progress: Callable[[str], None],
    work_time_remaining: Callable[[], float] | None,
    retained_offset: int,
) -> dict[str, Any]:
    execution = verify._Execution(
        prepared,
        checkpoint,
        progress=progress,
        work_time_remaining=work_time_remaining,
        retained_offset=retained_offset,
    )
    destination = prepared.request.destination
    verify._write(
        destination / "request.json",
        verify._json_bytes(
            {
                "scope": SCOPE,
                "checks": checks,
                "source_sha256": prepared.snapshot.archive_sha256,
                "run_id": prepared.run_id,
            }
        ),
    )
    build_root = verify._prepare_build_tree(prepared, "candidate")
    cgroup = execution.root
    inspect_delegated_root(cgroup, prepared.request.allocation)
    package_libraries = (
        ()
        if prepared.environment is None
        else tuple(package.build_library for package in prepared.environment.packages)
    )
    build_products: dict[str, Path] = {}
    required_builds: dict[str, set[str]] = {}
    outcomes: dict[str, dict[str, Any]] = {}
    can_continue = True
    clean = True

    def stage(
        row: dict[str, Any],
        name: str,
        command: tuple[str, ...],
        mounts: tuple[Mount, ...],
        *,
        build: bool = False,
        search: str = "",
    ) -> ProcessResult:
        result = execution.stage(
            name,
            command,
            mounts=mounts,
            environment={"LEAN_PATH": search} if search else None,
            build_role="candidate" if build else None,
        )
        row["stages"].append(name)
        row["returncode"] = result.returncode
        row["cleanup_confirmed"] = result.cleanup_confirmed
        return result

    execution._account(destination)
    for check in checks:
        identity = check["id"]
        blockers = [key for key in check["requires"] if outcomes[key]["status"] != "PASS"]
        row: dict[str, Any] = {
            "id": identity,
            "status": "BLOCKED" if blockers else "UNSTARTED",
            "blocked_by": blockers,
            "stages": [],
            "returncode": None,
            "cleanup_confirmed": None,
            "diagnostic": None,
            "axioms": None,
        }
        outcomes[identity] = row
        if blockers or not can_continue:
            continue
        ancestors: set[str] = set()
        for parent in check["requires"]:
            ancestors.update(required_builds[parent])
        required_builds[identity] = ancestors
        before = len(execution.records)
        merged: tempfile.TemporaryDirectory[str] | None = None
        try:
            if "module" in check:
                name = f"build-{identity}"
                result = stage(
                    row,
                    name,
                    (
                        "/opt/lean/bin/lake",
                        "--offline",
                        "--no-cache",
                        "--fail-fast",
                        "-d",
                        "/inputs/proofs/candidate",
                        "--file=/inputs/proofs/candidate/lakefile.toml",
                        "build",
                        "+" + check["module"] + ":olean",
                    ),
                    verify._build_mounts(
                        execution,
                        "candidate",
                        build_root,
                        isolated_lake=destination / "lake" / identity / ".lake",
                    ),
                    build=True,
                )
                if verify._baseline_complete(result) and result.returncode == 0:
                    library = execution.stage_directories[name] / "scratch/build/lib/lean"
                    verify._inspect_compiled_tree(library)
                    expected = library.joinpath(*check["module"].split(".")).with_suffix(".olean")
                    if not expected.is_file():
                        raise NativeError("Selected build did not retain its module artifact")
                    build_products[identity] = library
                    ancestors.add(identity)
            else:
                sources = [path for key, path in build_products.items() if key in ancestors]
                if len(sources) > 1:
                    merged = tempfile.TemporaryDirectory(dir=destination / "lake")
                    combined = Path(merged.name)
                    _merge_libraries(sources, combined)
                    sources = [combined]
                libraries = tuple(
                    Mount(path, f"/inputs/libraries/{index}")
                    for index, path in enumerate((*sources, *package_libraries))
                )
                search = ":".join(mount.destination for mount in libraries)
                base = (Mount(Path("/opt/lean"), "/opt/lean"), *libraries)
                name = f"scratch-{identity}"
                result = stage(
                    row,
                    name,
                    (
                        "/opt/lean/bin/lean",
                        "-j1",
                        "-s16384",
                        "-DwarningAsError=true",
                        "--root=/inputs",
                        "-o",
                        "/work/ODProofScratch.olean",
                        "/inputs/ODProofScratch.lean",
                    ),
                    (*base, Mount(build_root / check["scratch"], "/inputs/ODProofScratch.lean")),
                    search=search,
                )
                if verify._baseline_complete(result) and result.returncode == 0:
                    compiled = execution.stage_directories[name] / "scratch"
                    verify._inspect_compiled_tree(compiled)
                    name = f"axioms-{identity}"
                    script = verify._package_root() / "lean/FocusedAxioms.lean"
                    result = stage(
                        row,
                        name,
                        (
                            "/opt/lean/bin/lean",
                            "-j1",
                            "-s16384",
                            "--run",
                            "/inputs/FocusedAxioms.lean",
                            *(
                                f"{root}={check['type_witnesses'][root]}"
                                if "type_witnesses" in check
                                else root
                                for root in check["axioms"]
                            ),
                        ),
                        (
                            *base,
                            Mount(compiled, "/inputs/scratch"),
                            Mount(script, "/inputs/FocusedAxioms.lean"),
                        ),
                        search=":".join(filter(None, ("/inputs/scratch", search))),
                    )
                    if verify._baseline_complete(result) and result.returncode == 0:
                        actual = _readback(
                            execution.stage_directories[name] / "stdout.bin", check["axioms"]
                        )
                        row["axioms"] = actual
                        if any(
                            "sorryAx" in axioms or not set(axioms) <= set(check["axioms"][root])
                            for root, axioms in actual.items()
                        ):
                            row["status"] = "FAIL"
                            row["diagnostic"] = "A requested declaration uses a disallowed axiom"
                            continue
            can_continue = verify._stage_can_continue(result)
            clean = clean and result.cleanup_confirmed
            if (
                can_continue
                and not result.timed_out
                and result.resource_error is None
                and result.returncode is not None
                and result.returncode >= 0
            ):
                row["status"] = "PASS" if result.returncode == 0 else "FAIL"
            else:
                row["status"] = "INCOMPLETE"
            if row["status"] != "PASS":
                row["diagnostic"] = (
                    _diagnostic(execution.stage_directories[name]) or result.resource_error
                )
                if row["diagnostic"] is None:
                    row["diagnostic"] = (
                        "Stage deadline reached" if result.timed_out else "Stage did not pass"
                    )
        except (verify.ExecutionStopped, NativeError, OSError, ValueError) as error:
            row["status"] = "INCOMPLETE"
            row["diagnostic"] = str(error)[:400]
            records = execution.records[before:]
            row["stages"] = [record["name"] for record in records]
            if records:
                row["returncode"] = records[-1]["returncode"]
                row["cleanup_confirmed"] = records[-1]["cleanup_confirmed"]
            clean = clean and (
                not records
                and isinstance(error, verify.ExecutionStopped)
                or bool(records)
                and all(record["cleanup_confirmed"] is True for record in records)
            )
            can_continue = False
        finally:
            if merged is not None:
                merged.cleanup()
    execution.check_extracted_sources(prepared.snapshot, build_root)
    succeeded = all(row["status"] == "PASS" for row in outcomes.values())
    rejected = any(row["status"] == "FAIL" for row in outcomes.values())
    return {
        "kind": RESULT_KIND,
        "scope": SCOPE,
        "run_id": prepared.run_id,
        "source_sha256": prepared.snapshot.archive_sha256,
        "checks": list(outcomes.values()),
        "stages": execution.records,
        "cleanup": "CONFIRMED" if clean else "UNKNOWN",
        "exit_code": 0 if succeeded and clean else 1 if rejected else 3,
        "retained_bytes": execution.used_storage,
    }
