import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2657
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2657.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2657
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 3 of seed 2657 transfers into seed 2708 of the actual mixed atlas. -/
theorem cap3 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2657).r)
    (hit : (Seed2657.caps 3).Hits (rows roots c1 other 2657).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2657
      (.seed (.t0 2708 Shard2657to2658.row2657cap3.winding)) w := by
  let src : Fin charts.length := ⟨6, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨31, by rw [count]; decide⟩
  have source : ids src = 2657 := rfl
  have target : ids dst = 2708 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2657.caps 3).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2657to2658.row2657cap3_valid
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

/-- The published cap 5 of seed 2657 transfers into seed 2711 of the actual mixed atlas. -/
theorem cap5 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2657).r)
    (hit : (Seed2657.caps 5).Hits (rows roots c1 other 2657).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2657
      (.seed (.t0 2711 Shard2657to2658.row2657cap5.winding)) w := by
  let src : Fin charts.length := ⟨6, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨33, by rw [count]; decide⟩
  have source : ids src = 2657 := rfl
  have target : ids dst = 2711 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2657.caps 5).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2657to2658.row2657cap5_valid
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

#print axioms cap3
#print axioms cap5
run_cmd do
  for decl in [``cap3, ``cap5] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2657
