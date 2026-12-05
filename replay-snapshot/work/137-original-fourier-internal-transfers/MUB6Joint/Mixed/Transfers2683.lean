import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2683
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2683.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2683
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 2 of seed 2683 transfers into seed 2690 of the actual mixed atlas. -/
theorem cap2 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2683).r)
    (hit : (Seed2683.caps 2).Hits (rows roots c1 other 2683).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2683
      (.seed (.t0 2690 Shard2683to2684.row2683cap2.winding)) w := by
  let src : Fin charts.length := ⟨17, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨22, by rw [count]; decide⟩
  have source : ids src = 2683 := rfl
  have target : ids dst = 2690 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2683.caps 2).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2683to2684.row2683cap2_valid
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

/-- The published cap 3 of seed 2683 transfers into seed 2634 of the actual mixed atlas. -/
theorem cap3 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2683).r)
    (hit : (Seed2683.caps 3).Hits (rows roots c1 other 2683).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2683
      (.seed (.t0 2634 Shard2683to2684.row2683cap3.winding)) w := by
  let src : Fin charts.length := ⟨17, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨3, by rw [count]; decide⟩
  have source : ids src = 2683 := rfl
  have target : ids dst = 2634 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2683.caps 3).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2683to2684.row2683cap3_valid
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

/-- The published cap 4 of seed 2683 transfers into seed 2717 of the actual mixed atlas. -/
theorem cap4 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2683).r)
    (hit : (Seed2683.caps 4).Hits (rows roots c1 other 2683).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2683
      (.seed (.t0 2717 Shard2683to2684.row2683cap4.winding)) w := by
  let src : Fin charts.length := ⟨17, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨39, by rw [count]; decide⟩
  have source : ids src = 2683 := rfl
  have target : ids dst = 2717 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2683.caps 4).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2683to2684.row2683cap4_valid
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

/-- The published cap 6 of seed 2683 transfers into seed 2722 of the actual mixed atlas. -/
theorem cap6 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2683).r)
    (hit : (Seed2683.caps 6).Hits (rows roots c1 other 2683).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2683
      (.seed (.t0 2722 Shard2683to2684.row2683cap6.winding)) w := by
  let src : Fin charts.length := ⟨17, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨44, by rw [count]; decide⟩
  have source : ids src = 2683 := rfl
  have target : ids dst = 2722 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2683.caps 6).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2683to2684.row2683cap6_valid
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

/-- The published cap 8 of seed 2683 transfers into seed 2725 of the actual mixed atlas. -/
theorem cap8 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2683).r)
    (hit : (Seed2683.caps 8).Hits (rows roots c1 other 2683).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2683
      (.seed (.t0 2725 Shard2683to2684.row2683cap8.winding)) w := by
  let src : Fin charts.length := ⟨17, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨47, by rw [count]; decide⟩
  have source : ids src = 2683 := rfl
  have target : ids dst = 2725 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2683.caps 8).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2683to2684.row2683cap8_valid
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

/-- The published cap 9 of seed 2683 transfers into seed 2701 of the actual mixed atlas. -/
theorem cap9 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2683).r)
    (hit : (Seed2683.caps 9).Hits (rows roots c1 other 2683).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2683
      (.seed (.t0 2701 Shard2683to2684.row2683cap9.winding)) w := by
  let src : Fin charts.length := ⟨17, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨27, by rw [count]; decide⟩
  have source : ids src = 2683 := rfl
  have target : ids dst = 2701 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2683.caps 9).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2683to2684.row2683cap9_valid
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

/-- The published cap 31 of seed 2683 transfers into seed 2690 of the actual mixed atlas. -/
theorem cap31 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2683).r)
    (hit : (Seed2683.caps 31).Hits (rows roots c1 other 2683).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2683
      (.seed (.t0 2690 Shard2683to2684.row2683cap31.winding)) w := by
  let src : Fin charts.length := ⟨17, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨22, by rw [count]; decide⟩
  have source : ids src = 2683 := rfl
  have target : ids dst = 2690 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2683.caps 31).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2683to2684.row2683cap31_valid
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

/-- The published cap 36 of seed 2683 transfers into seed 2722 of the actual mixed atlas. -/
theorem cap36 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2683).r)
    (hit : (Seed2683.caps 36).Hits (rows roots c1 other 2683).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2683
      (.seed (.t0 2722 Shard2683to2684.row2683cap36.winding)) w := by
  let src : Fin charts.length := ⟨17, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨44, by rw [count]; decide⟩
  have source : ids src = 2683 := rfl
  have target : ids dst = 2722 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2683.caps 36).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2683to2684.row2683cap36_valid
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

/-- The published cap 38 of seed 2683 transfers into seed 2634 of the actual mixed atlas. -/
theorem cap38 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2683).r)
    (hit : (Seed2683.caps 38).Hits (rows roots c1 other 2683).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2683
      (.seed (.t0 2634 Shard2683to2684.row2683cap38.winding)) w := by
  let src : Fin charts.length := ⟨17, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨3, by rw [count]; decide⟩
  have source : ids src = 2683 := rfl
  have target : ids dst = 2634 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2683.caps 38).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2683to2684.row2683cap38_valid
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

#print axioms cap2
#print axioms cap3
#print axioms cap4
#print axioms cap6
#print axioms cap8
#print axioms cap9
#print axioms cap31
#print axioms cap36
#print axioms cap38
run_cmd do
  for decl in [``cap2, ``cap3, ``cap4, ``cap6, ``cap8, ``cap9, ``cap31, ``cap36, ``cap38] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2683
