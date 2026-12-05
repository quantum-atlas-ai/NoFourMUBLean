#!/usr/bin/env bash
set -euo pipefail
cd /home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201
while [[ -e /proc/4181164/stat ]]; do
  sleep 2
done
if rg -q '^LOCAL_CHECKPOINT ' native-fresh.log; then
  exec bash native-followup.sh
else
  exec bash native-followup.sh --with-replay-fixture
fi
