# odProof for Lean

odProof runs an independently selected set of Lean checks and produces a receipt that collaborators can inspect offline. This release candidate targets Lean 4.35.0 and Python 3.12. The hosted workflow runs inside a configured Modal Linux sandbox.

## Install and preview

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install 'odproof[modal] @ https://github.com/CheyLoveday/odproof-public/releases/download/v0.1.0rc1/odproof-0.1.0rc1-py3-none-any.whl'
odproof --help
```

Download the [tagged source archive](https://github.com/CheyLoveday/odproof-public/archive/refs/tags/v0.1.0rc1.tar.gz),
extract it and run the example below from the extracted directory. The release
lists the SHA-256 hashes for the wheel and source distribution in
[dist.sha256](https://github.com/CheyLoveday/odproof-public/releases/download/v0.1.0rc1/dist.sha256).
Use the example allocation profile after reviewing its finite VM and
containment limits. Set `ODPROOF_APP`, `ODPROOF_IMAGE` and `ODPROOF_VOLUME` to
your existing Modal app, immutable `im-…` image ID and V2 evidence Volume name
or `id:vo-…`. The values below are inert placeholders for an offline preview.

```sh
demo=examples/lean-demo
odproof verify "$demo/candidate" demo-result \
  --reference "$demo/reference" --target Demo.answer \
  --protected-definition Demo.baseline \
  --modal --modal-app "${ODPROOF_APP:-preview-app}" \
  --modal-image "${ODPROOF_IMAGE:-im-PreviewOnly}" \
  --modal-volume "${ODPROOF_VOLUME:-preview-volume}" \
  --allocation-profile "$demo/allocation.json" --check-only > demo-preview.json
```

To run on Modal, set all three variables to real values and regenerate the
preview. Repeat the verify command without `--check-only`, adding
`--reviewed-preview demo-preview.json --campaign-budget CAMPAIGN.json --progress-json`.
The budget file contains `ceiling_usd`, `other_reserved_usd_per_run`,
`cpu_usd_per_core_hour` and `memory_usd_per_gib_hour`. Use the current selected
workspace rates and reserve separately for storage, staging and transfer.

Read the result with `odproof inspect demo-result --request demo-result.expected.json`.
Keep the independently acquired context alongside the receipt. After losing the connection to the worker, run `odproof recover demo-result` to
collect evidence from the existing run. If RC1 reports an upload failure before
the worker starts and cleanup is unresolved, run
`odproof recover demo-result --stop` to stop the exact VM.
`recover --settle-usage` accepts the exact billed amount. The ledger retains
those digits and rounds up to a millionth of a dollar when calculating exposure.

## Try a failure or a focused check

Use `"$demo/adverse"` as the candidate, keep the same reference and target, and
choose a fresh result name. Both projects compile. The changed protected
definition gives a comparison failure.

For a focused check, use `"$demo/candidate"` and a new result name. Keep the
Modal and allocation arguments, remove the reference, target and protected
definition flags, and add `--focused-checks "$demo/checks.json" --check-only`.
The selection builds the demo module and checks an independently written
statement witness and its axiom policy. The result reports `FOCUSED_CHECKS`.
Use RC1 focused checks with projects you trust. Strict verification records
six individual checker results, the requested comparison and applicable claim
disposition.

The CLI exits 0 for a completed pass, 1 for a confirmed adverse finding and
3 for incomplete verification or recovery. Reports give the completion,
verdict and selected Claim Closure assurance as distinct fields.

## Prepare a Modal image

Use the trusted-tool recipe in the release source at
`examples/modal-image/build.py`. Run it from a Python 3.12 environment with
`odproof[modal]` installed and pass the existing app and a new build receipt
path. Review the image build and storage charges before building. Use the
recorded immutable image ID when submitting and retain the toolchain and
checker digests. Select an existing V2 Volume for evidence. For a dependency
bearing project, supply its reviewed, digest-pinned prepared environment using
`--modal-environment PREFIX@SHA256`.

```sh
python examples/modal-image/build.py --app "$ODPROOF_APP" --receipt image-build.json
```

The [public release repository](https://github.com/CheyLoveday/odproof-public)
contains the source and examples.
