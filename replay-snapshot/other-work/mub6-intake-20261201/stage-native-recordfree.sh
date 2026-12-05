#!/bin/bash
set -euo pipefail
t=/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201
target="$1"
if [[ ! -f "$t/native-recordfree-fresh.exit" || $(cat "$t/native-recordfree-fresh.exit") == 0 ]]; then
  echo 'staging requires a completed nonzero previous replay' >&2
  exit 2
fi
rsync -aH --exclude='/no-four/.lake/qatlas-runtime/' --stats "$t/no-four" "$t/elan-native" "$target/"
python3 "$t/verify-mapped-copy.py" "$t" "$target" "$t/recordfree-all-mapped-files.txt" "$target/mapped-manifest.sha256"
git -C "$target/no-four" rev-parse HEAD
git -C "$target/no-four/.lake/packages/mathlib" rev-parse HEAD
git -C "$target/no-four/.lake/packages/hadamard6_formal" rev-parse HEAD
