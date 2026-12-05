"""Specialize the existing analytic side and completion lemmas to the retained seed 1 coordinates."""
from pathlib import Path
import sys
from time import sleep

from continue_proofs_dec03 import build,t

repo=t.parent/"mub6-fourier-sc175-20261204"
joint=repo/"pursuits/mub6/formalization/joint"
current=t/"oq-mub6-70cd56c9"
proof=t/"group00-geometry-qa"
relative=Path("QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSeedOneGerm.lean")
original="MUB6Joint.MixedFourier.PilotGerms"
ns="QatlibOpenQuestions.MUB6.SeedAtlas.SeedOneGerm"
side=(joint/"MUB6Joint/Mixed/Group00Germs.lean").read_text()
side=side[:side.index("\nsection\nopen Record2569")]
for index in ("2346","2569","2598","2634"):
    side=side.replace(f"import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record{index}\n","")
side=side.replace("import Lean.Util.CollectAxioms\n","").replace("import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSideGerm\n","")
side=side.replace(original,ns).replace("Record2346","Record0001")
side=side.replace("horizontal2346","horizontal_germ").replace("vertical2346","vertical_germ")
side=side.replace("seed 2346","seed 1")
side=side.replace("open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas",
                  "open QatlibOpenQuestions.MUB6.SeedSide")
side=side.replace("open QatlibOpenQuestions.MUB6.SeedSide\nopen Center Orientation SideGerm Trig Metric Filter\nopen scoped Topology\nnamespace "+ns,
                  "namespace "+ns+"\nopen QatlibOpenQuestions.MUB6.SeedSide\nopen Center Orientation SideGerm Trig Metric Filter\nopen scoped Topology")
phys=(joint/"MUB6Joint/Mixed/Group00PhysicalGerms.lean").read_text()
first=phys.index("namespace "+original)
last=phys.index("\nsection\nopen Trig.Record2569")
body=phys[first:last]
body=body.replace(original,ns,1).replace("open Trig.Record2346","open Trig.Record0001")
body=body.replace("physical2346","physical_germ").replace("horizontal2346","horizontal_germ").replace("vertical2346","vertical_germ")
body=body.replace("seed 2346","seed 1")
body=body.replace("open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas",
                  "open QatlibOpenQuestions.MUB6.SeedSide")
header="""module

public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSideGerm
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierPilotPhysicalCenters
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceEnclosure
import Mathlib.Tactic.FunProp
import Lean.Util.CollectAxioms

/-!
# The physical Hadamard germ at the second published seed
oq_supports: mub6
-/

@[expose] public section
"""
text=header+side+"\nend "+ns+"\n\n"+body+f"""

#print axioms physical_germ
run_cmd do
  for decl in #[``horizontal_germ, ``vertical_germ, ``physical_germ] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {{ax}}"

end {ns}
"""
(current/relative).write_text(text)
(proof/relative).write_text(text)

actual=(t/"four-center-rectangles/Actual2346.lean").read_text()
actual=actual.replace("import MUB6Joint.PilotBox.Gauge2346","import MUB6Joint.PilotBox.Gauge0001")
actual=actual.replace("import MUB6Joint.PilotGram.Stored2346","import MUB6Joint.PilotGram.Stored0001")
actual=actual.replace("import Lean.Util.CollectAxioms",f"import {'.'.join(relative.with_suffix('').parts)}\nimport Lean.Util.CollectAxioms")
actual=actual.replace("namespace MUB6Joint.PilotBox.Actual","namespace MUB6Joint.PilotBox.ActualGerm0001")
actual=actual.replace("end MUB6Joint.PilotBox.Actual","end MUB6Joint.PilotBox.ActualGerm0001")
actual=actual.replace("Trig.Record2346","Trig.Record0001").replace("open MUB6Joint.MixedFourier.PilotGerms",
    "open SeedOneGerm MUB6Joint.PilotBox.Seed0001\nopen QatlibOpenQuestions.MUB6.SeedAtlas.FourierPilot")
actual=actual.replace("theorem seed2346","theorem germ").replace("``seed2346","``germ")
actual=actual.replace("#print axioms seed2346","#print axioms germ")
actual=actual.replace("Group00.seed2346.phases","stored").replace("physical2346 m","physical_germ m")
actual=actual.replace("MUB6Joint.PilotBox.Seed2346.center_gauge","MUB6Joint.PilotBox.Seed0001.center_gauge")
actual=actual.replace("Stored2346.physical_gram","Stored0001.physical_gram")
assert "2346" not in actual and "PilotGerms" not in actual
(proof/"MUB6Joint/PilotBox/ActualGerm0001.lean").write_text(actual)

def await_pass(check):
    log=t/(check+".log")
    mark=log.with_suffix(".exit")
    while not (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns):
        sleep(25)
    assert mark.read_text().strip()=="0",log

print("Prepared the original seed 1 signed side continuation and its physical Gram consumer.",flush=True)
if "--build" in sys.argv:
    await_pass("seed1-two-original-side-roots-at-published-center-on-current-lock")
    build("seed1-analytic-physical-germ-from-original-two-sides",current,
          ["QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedOneGerm"],4)
    for key in ("seed1-physical-stored-horizontal-gauge","seed1-physical-frozen-normal-gram"):
        await_pass(key)
    build("seed1-physical-germ-with-matched-center-and-frozen-normal-gram",proof,
          ["MUB6Joint.PilotBox.ActualGerm0001"],4)
