#!/usr/bin/env bash
curl --fail --location --connect-timeout 20 --max-time 240 \
  https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst \
  --output /tmp/lean.tar.zst
printf '%s  /tmp/lean.tar.zst\n' 7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d | sha256sum --check --strict
mkdir -p /opt/lean
tar --zstd -xf /tmp/lean.tar.zst -C /opt/lean --strip-components=1
rm /tmp/lean.tar.zst
/opt/lean/bin/lean --version
/usr/bin/python3 --version
/usr/bin/bwrap --version
sha256sum /opt/lean/bin/{lean,lake,leanchecker,leanchecker-paranoid,lean4lean,nanoda_bin,con-leche,con-ron} \
  | tee /opt/lean/odproof-tool-sha256
