import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.PilotT0Seed2598
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2598.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2598
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 4 of seed 2598 transfers into seed 2346 of the actual mixed atlas. -/
theorem cap4 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2598).r)
    (hit : (Seed2598.caps 4).Hits (rows roots c1 other 2598).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2598
      (.seed (.t0 2346 Shard2598to2599.row2598cap4.winding)) w := by
  let src : Fin charts.length := ⟨2, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨0, by rw [count]; decide⟩
  have source : ids src = 2598 := rfl
  have target : ids dst = 2346 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2598.caps 4).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2598to2599.row2598cap4_valid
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

/-- The published cap 6 of seed 2598 transfers into seed 2670 of the actual mixed atlas. -/
theorem cap6 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2598).r)
    (hit : (Seed2598.caps 6).Hits (rows roots c1 other 2598).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2598
      (.seed (.t0 2670 Shard2598to2599.row2598cap6.winding)) w := by
  let src : Fin charts.length := ⟨2, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨10, by rw [count]; decide⟩
  have source : ids src = 2598 := rfl
  have target : ids dst = 2670 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2598.caps 6).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2598to2599.row2598cap6_valid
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

/-- The published cap 8 of seed 2598 transfers into seed 2677 of the actual mixed atlas. -/
theorem cap8 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2598).r)
    (hit : (Seed2598.caps 8).Hits (rows roots c1 other 2598).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2598
      (.seed (.t0 2677 Shard2598to2599.row2598cap8.winding)) w := by
  let src : Fin charts.length := ⟨2, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨12, by rw [count]; decide⟩
  have source : ids src = 2598 := rfl
  have target : ids dst = 2677 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2598.caps 8).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2598to2599.row2598cap8_valid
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
#print axioms cap6
#print axioms cap8
run_cmd do
  for decl in [``cap4, ``cap6, ``cap8] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2598
