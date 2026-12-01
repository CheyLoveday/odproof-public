"""Exercise the installed commands with the public, provider-free examples."""

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
DEMO = ROOT / "examples/lean-demo"


def cli(name, *arguments, cwd):
    env = os.environ.copy()
    env.pop("PYTHONPATH", None)
    return subprocess.run(
        [str(Path(sys.executable).with_name(name)), *map(str, arguments)],
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        check=True,
    ).stdout


@pytest.mark.parametrize("name", ["odproof", "formal-code"])
def test_command_names_and_documented_strict_preview(name, tmp_path):
    assert cli(name, "--help", cwd=tmp_path).startswith(f"usage: {name} ")
    report = json.loads(
        cli(
            name,
            "verify",
            DEMO / "candidate",
            tmp_path / "result",
            "--reference",
            DEMO / "reference",
            "--target",
            "Demo.answer",
            "--protected-definition",
            "Demo.baseline",
            "--modal",
            "--modal-app",
            "preview-app",
            "--modal-image",
            "im-PreviewOnly",
            "--modal-volume",
            "preview-volume",
            "--allocation-profile",
            DEMO / "allocation.json",
            "--check-only",
            cwd=tmp_path,
        )
    )
    assert report["operation"] == "modal-preview"
    assert report["source_inventory"]["candidate"]["lean_files"] == 1
    assert report["source_inventory"]["reference"]["lean_files"] == 1
    assert not (tmp_path / "result").exists()


def test_focused_preview_uses_the_checked_in_witness(tmp_path):
    selected = json.loads((DEMO / "checks.json").read_bytes())
    check = selected["checks"][1]
    witness = DEMO / "candidate" / check["scratch"]
    assert hashlib.sha256(witness.read_bytes()).hexdigest() == check["sha256"]
    report = json.loads(
        cli(
            "odproof",
            "verify",
            DEMO / "candidate",
            tmp_path / "result",
            "--focused-checks",
            DEMO / "checks.json",
            "--modal",
            "--modal-app",
            "preview-app",
            "--modal-image",
            "im-PreviewOnly",
            "--modal-volume",
            "preview-volume",
            "--allocation-profile",
            DEMO / "allocation.json",
            "--check-only",
            cwd=tmp_path,
        )
    )
    assert report["operation"] == "modal-preview"
    assert report["scope"] == "FOCUSED_CHECKS"
    assert not (tmp_path / "result").exists()
