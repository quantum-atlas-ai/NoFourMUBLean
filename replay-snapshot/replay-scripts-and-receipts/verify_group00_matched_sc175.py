"""Consume the SC175 exclusions at the original matched Group00 charts."""

from pathlib import Path
import json
import re
from shutil import copy2
import time

from continue_proofs_dec03 import build, t, strict

SOURCE = strict / ".lake/mub6-joint/work/package"
CURRENT = t / "sc175-upper-four-source-joint"
PILOT = "MUB6Joint.PilotBox."
MIXED = "MUB6Joint.Mixed."
BASE = MIXED + "Group00MatchedSC175"
SC175 = "fourier-four-published-enclosures-via-checked-roots"
TRANSPORT = "group00-affine-certificate-uses-audited-local-exclusion-current-lock"
ORIGINAL = "group00-original-2346-global-atlas-consumer-kernel"
FROBENIUS = "group00-original-2346-frobenius-ball-and-atlas-kernel"
FACTORED = "group00-original-2346-factored-ball-and-atlas-kernel"
ORIGINAL_GROUP = "group00-all-original-balls-and-atlas-indices"
FROBENIUS_GROUP = "group00-frobenius-all-original-balls-and-atlas-indices"
ROWWISE = "group00-original-2346-rowwise-ball-and-atlas-kernel"
ROWWISE_GROUP = "group00-rowwise-all-original-balls-and-atlas-indices"
SHARED_LAYERS = {
    MIXED + "Core": t / "DirectAffineConsumer.lean",
    MIXED + "FourierChart": t / "97-atlas-consumes-exclusions/FourierChart.lean",
}


def verified(key):
    log, mark = (t / (key + suffix) for suffix in (".log", ".exit"))
    return (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns >= log.stat().st_mtime_ns
            and mark.read_text().strip() == "0")


def joint_path(name):
    return Path(*name.split(".")).with_suffix(".lean")


def modules_from_source(*roots):
    seen = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        path = joint_path(name)
        exact = SOURCE / path
        target = CURRENT / path
        if name in SHARED_LAYERS:
            direct = SHARED_LAYERS[name].read_bytes()
            if target.is_file() and target.read_bytes() == exact.read_bytes():
                target.write_bytes(direct)
            assert target.read_bytes() == direct, target
            exact = SHARED_LAYERS[name]
        if exact.is_file():
            if target.exists():
                if target.read_bytes() != exact.read_bytes():
                    raise ValueError(f"Conflicting proof sources at {target}")
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                copy2(exact, target)
        elif not target.is_file():
            raise FileNotFoundError(path)
        for dep in re.findall(r"^(?:public |meta )?import (MUB6Joint\.[\w.]+)", target.read_text(), re.M):
            pending.append(dep)
    return seen


def stage_case(provider, group=False):
    checked = "CertifiedGroup00" if group else "CertifiedMatched2346"
    checked = provider + checked
    modules_from_source(PILOT + checked)
    mod = "CheckedGroup00SC175" if group else "CheckedSeed2346SC175"
    name = MIXED + mod
    variable = "(i : Fin 4) " if group else ""
    index = "i" if group else "0"
    match_arg = " i" if group else ""
    claim = "group00_excludes" if group else "seed2346_excludes"
    source = f"""import {BASE}
import {PILOT}{checked}
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2

/-- The certified original row is ready for lookup at its published atlas index. -/
noncomputable def {claim}_row {variable}: Mixed.SeedBallCert :=
  certified {index} (MUB6Joint.PilotBox.{checked}.matched{match_arg})

/-- The original matched chart and the verified SC175 tree and graph exclude quartets on the released ball. -/
theorem {claim} {variable}{{K : Mat6}} (had : Hadamard6.IsHadamard K) (w : Fin 4 → ℝ)
    (within : wnorm w ≤ ((Pilot.chart {index}).entry.2.val.radius : ℝ))
    (matched : MatchedO (Pilot.chart {index}).orient
      (seedOf ((fun j => ((Pilot.chart {index}).theta j : ℝ)) +
        ((Rat.castHom ℝ).mapMatrix (Pilot.chart {index}).frame).mulVec w)) K) :
    ¬ QuartetEdge K :=
  excludes_chart {index} (MUB6Joint.PilotBox.{checked}.matched{match_arg}) had w within matched

#print axioms {claim}
#print axioms {claim}_row
run_cmd do
  for decl in [``{claim}, ``{claim}_row] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end MUB6Joint.MixedFourier.SourceTube
"""
    target = CURRENT / joint_path(name)
    if target.is_file():
        assert target.read_text() == source
    else:
        target.write_text(source)
    return name


def wait_for_provider(*providers):
    while True:
        for gate, prefix in providers:
            if verified(gate):
                return prefix
        time.sleep(25)


if __name__ == "__main__":
    lock = json.loads((CURRENT / "lake-manifest.json").read_bytes())
    rev, = [dep["rev"] for dep in lock["packages"] if dep["name"] == "Qatlib"]
    assert rev == "93adf0b6c772cbd59b1197a7b3b9135548edb82f"
    while not (verified(SC175) and verified(TRANSPORT)):
        time.sleep(25)
    modules_from_source(BASE)
    build("group00-sc175-exclusion-on-original-matched-charts", CURRENT, [BASE], 6)
    first = stage_case(wait_for_provider((ORIGINAL, ""), (ROWWISE, "Rowwise"),
                                         (FROBENIUS, "Frobenius"), (FACTORED, "Factored")))
    build("group00-original-2346-closed-local-exclusion-current-lock", CURRENT, [first], 8)
    group = stage_case(wait_for_provider((ORIGINAL_GROUP, ""), (ROWWISE_GROUP, "Rowwise"),
                                         (FROBENIUS_GROUP, "Frobenius")), group=True)
    build("group00-four-original-closed-local-exclusions-current-lock", CURRENT, [group], 8)
