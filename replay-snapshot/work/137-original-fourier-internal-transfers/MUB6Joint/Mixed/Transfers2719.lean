import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2719
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2719.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2719
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 1 of seed 2719 transfers into seed 2717 of the actual mixed atlas. -/
theorem cap1 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2719).r)
    (hit : (Seed2719.caps 1).Hits (rows roots c1 other 2719).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2719
      (.seed (.t0 2717 Shard2719to2720.row2719cap1.winding)) w := by
  let src : Fin charts.length := ⟨41, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨39, by rw [count]; decide⟩
  have source : ids src = 2719 := rfl
  have target : ids dst = 2717 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2719.caps 1).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2719to2720.row2719cap1_valid
    (by unfold AffineCaps.NamesCap; decide +kernel) ?_ ?_ srcSphere srcHit
  · apply realizes_at roots c1 other src
    · decide +kernel
    · intro i
      fin_cases i <;> decide +kernel
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    · decide +kernel
  · apply realizes_at roots c1 other dst
    · decide +kernel
    · intro i
      fin_cases i <;> decide +kernel
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    · decide +kernel

/-- The published cap 3 of seed 2719 transfers into seed 2723 of the actual mixed atlas. -/
theorem cap3 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2719).r)
    (hit : (Seed2719.caps 3).Hits (rows roots c1 other 2719).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2719
      (.seed (.t0 2723 Shard2719to2720.row2719cap3.winding)) w := by
  let src : Fin charts.length := ⟨41, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨45, by rw [count]; decide⟩
  have source : ids src = 2719 := rfl
  have target : ids dst = 2723 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2719.caps 3).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2719to2720.row2719cap3_valid
    (by unfold AffineCaps.NamesCap; decide +kernel) ?_ ?_ srcSphere srcHit
  · apply realizes_at roots c1 other src
    · decide +kernel
    · intro i
      fin_cases i <;> decide +kernel
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    · decide +kernel
  · apply realizes_at roots c1 other dst
    · decide +kernel
    · intro i
      fin_cases i <;> decide +kernel
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    · decide +kernel

#print axioms cap1
#print axioms cap3
run_cmd do
  for decl in [``cap1, ``cap3] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2719
