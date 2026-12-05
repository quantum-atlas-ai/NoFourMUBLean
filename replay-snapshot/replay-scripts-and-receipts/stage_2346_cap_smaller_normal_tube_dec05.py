"""Calibrate the original 2346 chart on the smaller normal tube needed by cap 1."""
from pathlib import Path

from continue_proofs_dec03 import build, t

project = t/"group00-geometry-qa"
pilot = project/"MUB6Joint/PilotBox"
prefix = "MUB6Joint.PilotBox."


def write(file, text):
    path = pilot/file
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def once(source, old, fresh):
    assert source.count(old) == 1, old
    return source.replace(old, fresh)


def stage():
    write("Cap2346SmallBudget.lean", """import MUB6Joint.PilotBox.FrobeniusBudget
import MUB6Joint.PilotBox.QuadraticScalars
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346SmallBudget
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Recompute the derivative bound at the normal radius used by the first published cap. -/
def entry : QuadraticNumeric.Entry :=
  FrobeniusBudget.update { QuadraticNumeric.seed2346 with tau := 59/50000 }
    (3/65536) (6490425/16384) (10069105/32768) (1387377/65536) (1681855/8192)

/-- This smaller normal radius keeps the original parameter and phase budgets. -/
def limits := QuadraticScalars.ofDirect entry

/-- The original predictor is contractive on the smaller normal correction tube. -/
theorem accepted : limits.passes = true ∧ limits.r = Group00.seed2346.radius ∧
    limits.budget = Group00.seed2346.normal :=
  ⟨QuadraticScalars.passes entry (by unfold QuadraticNumeric.Entry.Valid; decide +kernel), rfl, rfl⟩

#print axioms accepted
run_cmd do
  for ax in ← Lean.collectAxioms ``accepted do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.PilotBox.Cap2346SmallBudget
""")
    name = "Cap2346SmallBall"
    source = (pilot/"FrobeniusPhysicalBall2346.lean").read_text()
    source = source.replace("namespace MUB6Joint.PilotBox.FrobeniusPhysicalBall2346",
                            "namespace "+prefix+name)
    source = source.replace("end MUB6Joint.PilotBox.FrobeniusPhysicalBall2346","end "+prefix+name)
    _, _, source_content = source.partition("set_option autoImplicit false")
    source = f"import {prefix}FrobeniusPhysicalBall2346\nimport {prefix}Cap2346SmallBudget\n\nset_option autoImplicit false" + source_content
    start = source.index("/-- The original left projection")
    end = source.index("private noncomputable def uMax", start)
    source = source[:start] + """open FrobeniusPhysicalBall2346 (w u h CenterJets normalJet)

/-- The same phase chart uses the smaller normal radius for cap 1. -/
abbrev limits := Cap2346SmallBudget.limits

""" + source[end:]
    start = source.index("/-- Evaluate a physical residual jet")
    end = source.index("private theorem slope",start)
    source = source[:start]+source[end:]
    source = source.replace("FrobeniusBudget.seed2346","Cap2346SmallBudget.entry")
    source = source.replace("norm_num [limits,QuadraticScalars.ofDirect,Cap2346SmallBudget.entry",
                            "norm_num [limits,Cap2346SmallBudget.limits,QuadraticScalars.ofDirect,Cap2346SmallBudget.entry")
    start = source.index("private theorem residual_formula")
    end = source.index("/-- Apply the checked center matrices",start)
    source = source[:start]+source[end:]
    start = source.index("  · intro p hp\n    have zero :=")
    end = source.index("#print axioms estimates", start)
    source = source[:start] + """  · exact (FrobeniusPhysicalBall2346.estimates H q base first phys jet).2

""" + source[end:]
    write(name+".lean",source)


if __name__ == "__main__":
    stage()
    build("group00-2346-cap-smaller-normal-tube-scalar",project,[prefix+"Cap2346SmallBudget"],4)
    build("group00-2346-cap-uniform-estimates-on-the-smaller-normal-tube",project,[prefix+"Cap2346SmallBall"],6)
