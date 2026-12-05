#!/bin/bash
set -euo pipefail
t=/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201
target="$1"
test "$(cat "$t/native-recordfree-fresh.exit")" = 124
rsync -aH --stats --exclude='/elan-native/toolchains/*/lake/cache/***' --include='/elan-native/***' --exclude='/no-four/.lake/qatlas-runtime/***' --exclude='**/.git/objects/***' --exclude='**/.lake/build/ir/***' --exclude='**/.lake/build/bin/***' --exclude='*.ilean' --exclude='*.ilean.hash' "$t/no-four" "$t/elan-native" "$target/"
python3 "$t/stage-native-git-roots.py" "$t" "$target"
python3 "$t/verify-mapped-copy.py" "$t" "$target" "$t/recordfree-all-mapped-files.txt" "$target/mapped-manifest.sha256"
