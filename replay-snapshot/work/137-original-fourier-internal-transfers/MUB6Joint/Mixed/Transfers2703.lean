import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2703
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2703.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2703
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 4 of seed 2703 transfers into seed 2721 of the actual mixed atlas. -/
theorem cap4 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2703).r)
    (hit : (Seed2703.caps 4).Hits (rows roots c1 other 2703).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2703
      (.seed (.t0 2721 Shard2703to2704.row2703cap4.winding)) w := by
  let src : Fin charts.length := ⟨29, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨43, by rw [count]; decide⟩
  have source : ids src = 2703 := rfl
  have target : ids dst = 2721 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2703.caps 4).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2703to2704.row2703cap4_valid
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

/-- The published cap 18 of seed 2703 transfers into seed 2708 of the actual mixed atlas. -/
theorem cap18 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2703).r)
    (hit : (Seed2703.caps 18).Hits (rows roots c1 other 2703).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2703
      (.seed (.t0 2708 Shard2703to2704.row2703cap18.winding)) w := by
  let src : Fin charts.length := ⟨29, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨31, by rw [count]; decide⟩
  have source : ids src = 2703 := rfl
  have target : ids dst = 2708 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2703.caps 18).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2703to2704.row2703cap18_valid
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

#print axioms cap4
#print axioms cap18
run_cmd do
  for decl in [``cap4, ``cap18] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2703
