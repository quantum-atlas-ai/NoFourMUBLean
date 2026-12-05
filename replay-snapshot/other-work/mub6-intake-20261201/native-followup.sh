#!/usr/bin/env bash
set -euo pipefail
check_root=/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201
intake_tree=/home/agony/.qatlas-lean-lib/tmp/mub6-library-20261201
upstream_tree="$check_root/no-four"
caps=(--allow-local-heavy --jobs 1 --lean-threads 1 --heavy-jobs 1 --memory-budget 8GiB --local-pool-cpu 4 --local-pool-mib 24576 --no-prepare)
export PATH="/home/agony/.qatlas-lean-lib/tmp/fluid-query-frames-20261130/venv/bin:$PATH"
export ELAN_HOME="$check_root/elan-native" XDG_RUNTIME_DIR=/run/user/1002 DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1002/bus
cd "$upstream_tree"
cp "$check_root/orthonormal-inputs/lakefile.toml" lakefile.toml
cp "$check_root/orthonormal-inputs/OrthonormalMaximum.lean" lean/NoFourMUBs/OQ/
cp "$check_root/orthonormal-inputs/"{BasisModel,BasisMatrixData,BasisMatrixBridge,UnitaryBasisData,UnitaryBasisBridge}.lean lean/QatlibOpenQuestions/OpenQuestions/MUB6/
cp "$intake_tree/pursuits/mub6/sources/no-four-mubs/OQ/"{TaoOrbit,RecordFree,Global,TaoLabel}.lean lean/NoFourMUBs/OQ/
cp "$intake_tree/QatlibOpenQuestions/OpenQuestions/MUB6/"TaoOrthogonalityGraph{Data,}.lean lean/QatlibOpenQuestions/OpenQuestions/MUB6/
cp "$check_root/published-orientation.lean" lean/NoFourMUBs/OQ/PublishedStrictSeedExistence.lean
cp "$check_root/published-specified.lean" lean/NoFourMUBs/OQ/PublishedSpecifiedSideCompletion.lean
cp "$check_root/published-three.lean" lean/NoFourMUBs/OQ/PublishedThree.lean
cp "$check_root/"{ThreeMatrixBases,Greatest,RecordFreeMaximum}.lean lean/NoFourMUBs/OQ/
targets=(NoFourMUBs.OQ.Greatest NoFourMUBs.OQ.OrthonormalMaximum NoFourMUBs.OQ.PublishedThree NoFourMUBs.OQ.RecordFree NoFourMUBs.OQ.RecordFreeMaximum NoFourMUBs.OQ.TaoOrbit NoFourMUBs.OQ.PublishedStrictSeedExistence NoFourMUBs.OQ.PublishedSpecifiedSideCompletion)
if [[ "${1:-}" == "--with-replay-fixture" ]]; then
  targets=(NoFourMUBs.OQ.ReplayFixture "${targets[@]}")
fi
qatlib-env --project "$upstream_tree" run "${caps[@]}" -- lake build "${targets[@]}" > "$check_root/native-followup.log" 2>&1
