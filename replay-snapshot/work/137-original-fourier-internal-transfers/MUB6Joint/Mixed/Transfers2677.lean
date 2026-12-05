import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2677
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2677.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2677
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 1 of seed 2677 transfers into seed 2700 of the actual mixed atlas. -/
theorem cap1 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2677).r)
    (hit : (Seed2677.caps 1).Hits (rows roots c1 other 2677).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2677
      (.seed (.t0 2700 Shard2677to2678.row2677cap1.winding)) w := by
  let src : Fin charts.length := ⟨12, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨26, by rw [count]; decide⟩
  have source : ids src = 2677 := rfl
  have target : ids dst = 2700 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2677.caps 1).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2677to2678.row2677cap1_valid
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

/-- The published cap 2 of seed 2677 transfers into seed 2670 of the actual mixed atlas. -/
theorem cap2 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2677).r)
    (hit : (Seed2677.caps 2).Hits (rows roots c1 other 2677).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2677
      (.seed (.t0 2670 Shard2677to2678.row2677cap2.winding)) w := by
  let src : Fin charts.length := ⟨12, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨10, by rw [count]; decide⟩
  have source : ids src = 2677 := rfl
  have target : ids dst = 2670 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2677.caps 2).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2677to2678.row2677cap2_valid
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

/-- The published cap 4 of seed 2677 transfers into seed 2724 of the actual mixed atlas. -/
theorem cap4 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2677).r)
    (hit : (Seed2677.caps 4).Hits (rows roots c1 other 2677).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2677
      (.seed (.t0 2724 Shard2677to2678.row2677cap4.winding)) w := by
  let src : Fin charts.length := ⟨12, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨46, by rw [count]; decide⟩
  have source : ids src = 2677 := rfl
  have target : ids dst = 2724 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2677.caps 4).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2677to2678.row2677cap4_valid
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

/-- The published cap 5 of seed 2677 transfers into seed 2687 of the actual mixed atlas. -/
theorem cap5 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2677).r)
    (hit : (Seed2677.caps 5).Hits (rows roots c1 other 2677).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2677
      (.seed (.t0 2687 Shard2677to2678.row2677cap5.winding)) w := by
  let src : Fin charts.length := ⟨12, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨19, by rw [count]; decide⟩
  have source : ids src = 2677 := rfl
  have target : ids dst = 2687 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2677.caps 5).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2677to2678.row2677cap5_valid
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

/-- The published cap 7 of seed 2677 transfers into seed 2726 of the actual mixed atlas. -/
theorem cap7 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2677).r)
    (hit : (Seed2677.caps 7).Hits (rows roots c1 other 2677).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2677
      (.seed (.t0 2726 Shard2677to2678.row2677cap7.winding)) w := by
  let src : Fin charts.length := ⟨12, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨48, by rw [count]; decide⟩
  have source : ids src = 2677 := rfl
  have target : ids dst = 2726 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2677.caps 7).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2677to2678.row2677cap7_valid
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

/-- The published cap 10 of seed 2677 transfers into seed 2693 of the actual mixed atlas. -/
theorem cap10 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2677).r)
    (hit : (Seed2677.caps 10).Hits (rows roots c1 other 2677).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2677
      (.seed (.t0 2693 Shard2677to2678.row2677cap10.winding)) w := by
  let src : Fin charts.length := ⟨12, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨24, by rw [count]; decide⟩
  have source : ids src = 2677 := rfl
  have target : ids dst = 2693 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2677.caps 10).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2677to2678.row2677cap10_valid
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

/-- The published cap 15 of seed 2677 transfers into seed 2598 of the actual mixed atlas. -/
theorem cap15 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2677).r)
    (hit : (Seed2677.caps 15).Hits (rows roots c1 other 2677).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2677
      (.seed (.t0 2598 Shard2677to2678.row2677cap15.winding)) w := by
  let src : Fin charts.length := ⟨12, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨2, by rw [count]; decide⟩
  have source : ids src = 2677 := rfl
  have target : ids dst = 2598 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2677.caps 15).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2677to2678.row2677cap15_valid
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
#print axioms cap2
#print axioms cap4
#print axioms cap5
#print axioms cap7
#print axioms cap10
#print axioms cap15
run_cmd do
  for decl in [``cap1, ``cap2, ``cap4, ``cap5, ``cap7, ``cap10, ``cap15] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2677
