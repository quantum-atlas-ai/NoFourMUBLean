#!/usr/bin/env bash
set -euo pipefail
check_root=/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201
upstream_tree="$check_root/no-four"
export PATH="/home/agony/.qatlas-lean-lib/tmp/fluid-query-frames-20261130/venv/bin:$PATH"
export ELAN_HOME="$check_root/elan-native" XDG_RUNTIME_DIR=/run/user/1002 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1002/bus
run_log=$1
shift
if [[ "$run_log" == "native-consumer-repair-1.log" ]]; then
  set -- "$@" NoFourMUBs.OQ.Greatest NoFourMUBs.OQ.OrthonormalMaximum NoFourMUBs.OQ.PublishedStrictSeedExistence NoFourMUBs.OQ.PublishedSpecifiedSideCompletion
fi
cd "$upstream_tree"
qatlib-env --project "$upstream_tree" run --allow-local-heavy --jobs 1 --lean-threads 1 --heavy-jobs 1 --memory-budget 8GiB --local-pool-cpu 4 --local-pool-mib 24576 --no-prepare -- lake build "$@" > "$check_root/$run_log" 2>&1
