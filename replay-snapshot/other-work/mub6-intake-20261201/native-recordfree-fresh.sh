#!/usr/bin/env bash
set -euo pipefail
check_root=/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201
upstream_tree="$check_root/no-four"
export PATH="/home/agony/.qatlas-lean-lib/tmp/fluid-query-frames-20261130/venv/bin:$PATH"
export ELAN_HOME="$check_root/elan-native" XDG_RUNTIME_DIR=/run/user/1002 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1002/bus
while [[ -e /proc/969994/stat ]]; do sleep 2; done
cd "$upstream_tree"
date --utc --iso-8601=seconds > "$check_root/native-recordfree-fresh.start"
set +e
qatlib-env --project "$upstream_tree" run --allow-local-heavy --jobs 1 --lean-threads 1 --heavy-jobs 1 --memory-budget 8GiB --local-pool-cpu 4 --local-pool-mib 24576 --no-prepare -- lake env leanchecker --fresh NoFourMUBs.OQ.RecordFreeMaximum > "$check_root/native-recordfree-fresh.log" 2>&1
command_status=$?
set -e
printf '%s\n' "$command_status" > "$check_root/native-recordfree-fresh.exit"
date --utc --iso-8601=seconds > "$check_root/native-recordfree-fresh.finish"
exit "$command_status"
