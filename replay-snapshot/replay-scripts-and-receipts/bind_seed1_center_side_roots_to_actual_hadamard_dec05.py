"""Join the original seed 1 side roots into a genuine Hadamard at the published corner."""
from pathlib import Path
from time import sleep

from continue_proofs_dec03 import build,t

p=t/"oq-mub6-70cd56c9"
source=p/"QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSeedOnePhysicalCenter.lean"
source.write_text("""module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierPilotPhysicalCenters
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record0001
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-!
# The physical center of the second published seed
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.SeedOnePhysicalCenter
open Matrix Metric QatlibOpenQuestions.MUB6.SeedSide
open FourierPilot Center Orientation SideGram Neighborhood Trig.Record0001

/-- The exact horizontal and vertical roots at original index 1 complete a
flat six-by-six matrix with the original corner and orthogonal rows and columns. -/
theorem physical : AtCenter horizontal vertical horizontalTheta horizontalCenter verticalCenter := by
  obtain ⟨h, hm, he, hd, hs⟩ := horizontal_oriented_root.exists
  obtain ⟨v, vm, ve, vd, vs⟩ := vertical_oriented_root.exists
  have order : transposeSeed (rationalPoint horizontalTheta) = rationalPoint verticalTheta := by
    funext i
    fin_cases i <;> rfl
  rw [← order] at ve
  exact ⟨h, v, hm, vm, he, ve, hs, vs, complete_roots he ve hd vd hs vs⟩

#print axioms physical
run_cmd do
  for ax in ← Lean.collectAxioms ``physical do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.SeedOnePhysicalCenter
""")
key="seed1-two-original-side-roots-at-published-center-on-current-lock"
log=t/(key+".log")
mark=log.with_suffix(".exit")
while not (log.is_file() and mark.is_file() and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns):
    sleep(25)
assert mark.read_text().strip()=="0",log
build("seed1-actual-physical-center-from-both-original-side-roots",p,
      ["QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedOnePhysicalCenter"],4)
