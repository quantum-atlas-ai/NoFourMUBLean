import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2730
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2730.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2730
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 6 of seed 2730 transfers into seed 2729 of the actual mixed atlas. -/
theorem cap6 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2730).r)
    (hit : (Seed2730.caps 6).Hits (rows roots c1 other 2730).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2730
      (.seed (.t0 2729 Shard2730to2731.row2730cap6.winding)) w := by
  let src : Fin charts.length := ⟨52, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨51, by rw [count]; decide⟩
  have source : ids src = 2730 := rfl
  have target : ids dst = 2729 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2730.caps 6).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2730to2731.row2730cap6_valid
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

#print axioms cap6
run_cmd do
  for decl in [``cap6] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2730
