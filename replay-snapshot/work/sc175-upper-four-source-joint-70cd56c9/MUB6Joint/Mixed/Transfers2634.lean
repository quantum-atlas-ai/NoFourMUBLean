import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.PilotT0Seed2634
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2634.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2634
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 0 of seed 2634 transfers into seed 2656 of the actual mixed atlas. -/
theorem cap0 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2634).r)
    (hit : (Seed2634.caps 0).Hits (rows roots c1 other 2634).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2634
      (.seed (.t0 2656 Shard2634to2635.row2634cap0.winding)) w := by
  let src : Fin charts.length := ⟨3, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨5, by rw [count]; decide⟩
  have source : ids src = 2634 := rfl
  have target : ids dst = 2656 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2634.caps 0).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2634to2635.row2634cap0_valid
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

/-- The published cap 1 of seed 2634 transfers into seed 2666 of the actual mixed atlas. -/
theorem cap1 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2634).r)
    (hit : (Seed2634.caps 1).Hits (rows roots c1 other 2634).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2634
      (.seed (.t0 2666 Shard2634to2635.row2634cap1.winding)) w := by
  let src : Fin charts.length := ⟨3, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨8, by rw [count]; decide⟩
  have source : ids src = 2634 := rfl
  have target : ids dst = 2666 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2634.caps 1).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2634to2635.row2634cap1_valid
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

/-- The published cap 2 of seed 2634 transfers into seed 2683 of the actual mixed atlas. -/
theorem cap2 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2634).r)
    (hit : (Seed2634.caps 2).Hits (rows roots c1 other 2634).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2634
      (.seed (.t0 2683 Shard2634to2635.row2634cap2.winding)) w := by
  let src : Fin charts.length := ⟨3, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨17, by rw [count]; decide⟩
  have source : ids src = 2634 := rfl
  have target : ids dst = 2683 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2634.caps 2).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2634to2635.row2634cap2_valid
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

/-- The published cap 4 of seed 2634 transfers into seed 2690 of the actual mixed atlas. -/
theorem cap4 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2634).r)
    (hit : (Seed2634.caps 4).Hits (rows roots c1 other 2634).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2634
      (.seed (.t0 2690 Shard2634to2635.row2634cap4.winding)) w := by
  let src : Fin charts.length := ⟨3, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨22, by rw [count]; decide⟩
  have source : ids src = 2634 := rfl
  have target : ids dst = 2690 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2634.caps 4).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2634to2635.row2634cap4_valid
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

/-- The published cap 8 of seed 2634 transfers into seed 2717 of the actual mixed atlas. -/
theorem cap8 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2634).r)
    (hit : (Seed2634.caps 8).Hits (rows roots c1 other 2634).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2634
      (.seed (.t0 2717 Shard2634to2635.row2634cap8.winding)) w := by
  let src : Fin charts.length := ⟨3, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨39, by rw [count]; decide⟩
  have source : ids src = 2634 := rfl
  have target : ids dst = 2717 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2634.caps 8).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2634to2635.row2634cap8_valid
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

/-- The published cap 38 of seed 2634 transfers into seed 2666 of the actual mixed atlas. -/
theorem cap38 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2634).r)
    (hit : (Seed2634.caps 38).Hits (rows roots c1 other 2634).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2634
      (.seed (.t0 2666 Shard2634to2635.row2634cap38.winding)) w := by
  let src : Fin charts.length := ⟨3, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨8, by rw [count]; decide⟩
  have source : ids src = 2634 := rfl
  have target : ids dst = 2666 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2634.caps 38).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2634to2635.row2634cap38_valid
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

#print axioms cap0
#print axioms cap1
#print axioms cap2
#print axioms cap4
#print axioms cap8
#print axioms cap38
run_cmd do
  for decl in [``cap0, ``cap1, ``cap2, ``cap4, ``cap8, ``cap38] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2634
