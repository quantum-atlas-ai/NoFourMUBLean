import MUB6Joint.CyclicColumn
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CyclicLevels
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.Seed0Levels
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6.Seed0CyclicLevels
open QatlibOpenQuestions.MUB6.StageCCyclicColumn
open QatlibOpenQuestions.MUB6.SeedAtlas

/-- Every integer column rejection at any of the four original resolutions proves
the release's exclusion of the entire bin for the physical seed-zero Stage C data. -/
theorem reject (l : Level) (b : Fin 5 → Fin l.size) (i : I6)
    (flag : l.band.miss (code (fun j => l.ticks b j - snap (FirstRoundedCenter.stored j (finSumFinEquiv i)))) = true)
    (δ : RMat6) (adm : Admissible FirstBall.directions FirstRecordFrame.gridH
        FirstRecordFrame.gridN FirstRecordFrame.gridCol FirstRecordFrame.gridF δ) :
    LeafRej FirstBall.gridCenter δ (fun j => (l.ticks b (finSumFinEquiv j) : ℝ)/576) l.half :=
  CyclicColumn.leaf_of_miss FirstRoundedCenter.stored (l.ticks b) l.half FirstRecordFrame.gridCol
    l.band (valid l) i flag δ (adm.2.1 i)

#print axioms reject
run_cmd do
  for ax in ← Lean.collectAxioms ``reject do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Levels
