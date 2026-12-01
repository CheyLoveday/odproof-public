"""Build the trusted odProof tool image on an existing, selected Modal app."""

import argparse
import hashlib
import json
from importlib.metadata import version
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--app", required=True)
    parser.add_argument("--receipt", required=True, type=Path)
    args = parser.parse_args()
    if version("modal") != "1.6.4":
        parser.error("Use the odproof[modal] SDK version, 1.6.4")
    import modal

    script = Path(__file__).with_name("install_lean.sh")
    record = {
        "status": "BUILD_INTENT",
        "app": args.app,
        "modal_sdk_version": "1.6.4",
        "lean_toolchain": "leanprover/lean4:v4.35.0",
        "install_script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
    }
    with args.receipt.open("x") as receipt:
        receipt.write(json.dumps(record, indent=2) + "\n")
    try:
        app = modal.App.lookup(args.app, create_if_missing=False)
        image = (
            modal.Image.debian_slim(python_version="3.12")
            .apt_install("bubblewrap", "zstd", "curl", "git", "libgmp10", "binutils")
            .run_commands(
                "test -x /usr/local/bin/python3.12 && ln -sfn /usr/local/bin/python3.12 /usr/bin/python3"
            )
            .add_local_file(script, "/tmp/odproof-install-lean.sh", copy=True)
            .run_commands("timeout 300 bash -eu -o pipefail /tmp/odproof-install-lean.sh")
        )
        with modal.enable_output():
            image = image.build(app)
        record.update(status="BUILT", image_id=image.object_id)
    except BaseException:
        record["status"] = "BUILD_UNCONFIRMED"
        raise
    finally:
        with args.receipt.open("a") as receipt:
            receipt.write(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    main()
