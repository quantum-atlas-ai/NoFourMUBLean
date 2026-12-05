#!/bin/bash
set -u
w=/home/agony/.qatlas-lean-lib/tmp/mub6-library-20261201
t=/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201
cd "$w" || exit 1
export PATH=/home/agony/.qatlas-lean-lib/tmp/fluid-query-frames-20261130/venv/bin:$PATH XDG_RUNTIME_DIR=/run/user/1002 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1002/bus QATLIB_POOL_WAIT_TIMEOUT=3600
qatlib-env --project "$w" run --jobs 1 --lean-threads 1 --no-prepare -- lake --no-build lean QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFirstHessianBound.lean > "$t/first-hessian-$1.log" 2>&1
s=$?
tail -100 "$t/first-hessian-$1.log" | cut -c1-350
exit "$s"
