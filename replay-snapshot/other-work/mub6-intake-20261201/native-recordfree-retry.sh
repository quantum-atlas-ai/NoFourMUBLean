#!/bin/bash
set -euo pipefail
t=/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201
target="$1"
cd "$target/no-four"
export PATH=/home/agony/.qatlas-lean-lib/tmp/fluid-query-frames-20261130/venv/bin:$PATH
export ELAN_HOME="$target/elan-native" XDG_RUNTIME_DIR=/run/user/1002 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1002/bus QATLIB_POOL_WAIT_TIMEOUT=43200
date --utc --iso-8601=seconds > "$t/native-recordfree-retry.start"
set +e
qatlib-env --project "$target/no-four" run --allow-local-heavy --jobs 1 --lean-threads 1 --heavy-jobs 1 --memory-budget 8GiB --local-pool-cpu 4 --local-pool-mib 24576 --stage-timeout 43200 --module-timeout 43200 --no-prepare -- lake env leanchecker --fresh NoFourMUBs.OQ.RecordFreeMaximum > "$t/native-recordfree-retry.log" 2>&1
s=$?
set -e
printf '%s\n' "$s" > "$t/native-recordfree-retry.exit"
date --utc --iso-8601=seconds > "$t/native-recordfree-retry.finish"
exit "$s"
