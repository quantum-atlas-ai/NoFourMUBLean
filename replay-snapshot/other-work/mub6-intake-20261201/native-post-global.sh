#!/usr/bin/env bash
set -euo pipefail
check_root=/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201
upstream_tree="$check_root/no-four"
caps=(--allow-local-heavy --jobs 1 --lean-threads 1 --heavy-jobs 1 --memory-budget 8GiB --local-pool-cpu 4 --local-pool-mib 24576 --no-prepare)
export PATH="/home/agony/.qatlas-lean-lib/tmp/fluid-query-frames-20261130/venv/bin:$PATH"
export ELAN_HOME="$check_root/elan-native" XDG_RUNTIME_DIR=/run/user/1002 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1002/bus
cd "$upstream_tree"
qatlib-env --project "$upstream_tree" run "${caps[@]}" -- lake env lean lean/NoFourMUBs/OQ/Global.lean > "$check_root/native-strict-direct.log" 2>&1
qatlib-env --project "$upstream_tree" run "${caps[@]}" -- lake env leanchecker --fresh NoFourMUBs.OQ.Global > "$check_root/native-fresh.log" 2>&1
