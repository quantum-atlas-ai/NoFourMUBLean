import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2700
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2700.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2700
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 1 of seed 2700 transfers into seed 2677 of the actual mixed atlas. -/
theorem cap1 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2700).r)
    (hit : (Seed2700.caps 1).Hits (rows roots c1 other 2700).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2700
      (.seed (.t0 2677 Shard2700to2701.row2700cap1.winding)) w := by
  let src : Fin charts.length := ⟨26, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨12, by rw [count]; decide⟩
  have source : ids src = 2700 := rfl
  have target : ids dst = 2677 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2700.caps 1).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2700to2701.row2700cap1_valid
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

/-- The published cap 9 of seed 2700 transfers into seed 2598 of the actual mixed atlas. -/
theorem cap9 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2700).r)
    (hit : (Seed2700.caps 9).Hits (rows roots c1 other 2700).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2700
      (.seed (.t0 2598 Shard2700to2701.row2700cap9.winding)) w := by
  let src : Fin charts.length := ⟨26, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨2, by rw [count]; decide⟩
  have source : ids src = 2700 := rfl
  have target : ids dst = 2598 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2700.caps 9).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2700to2701.row2700cap9_valid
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

/-- The published cap 10 of seed 2700 transfers into seed 2687 of the actual mixed atlas. -/
theorem cap10 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2700).r)
    (hit : (Seed2700.caps 10).Hits (rows roots c1 other 2700).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2700
      (.seed (.t0 2687 Shard2700to2701.row2700cap10.winding)) w := by
  let src : Fin charts.length := ⟨26, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨19, by rw [count]; decide⟩
  have source : ids src = 2700 := rfl
  have target : ids dst = 2687 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2700.caps 10).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2700to2701.row2700cap10_valid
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

/-- The published cap 11 of seed 2700 transfers into seed 2693 of the actual mixed atlas. -/
theorem cap11 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2700).r)
    (hit : (Seed2700.caps 11).Hits (rows roots c1 other 2700).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2700
      (.seed (.t0 2693 Shard2700to2701.row2700cap11.winding)) w := by
  let src : Fin charts.length := ⟨26, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨24, by rw [count]; decide⟩
  have source : ids src = 2700 := rfl
  have target : ids dst = 2693 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2700.caps 11).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2700to2701.row2700cap11_valid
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

/-- The published cap 12 of seed 2700 transfers into seed 2670 of the actual mixed atlas. -/
theorem cap12 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2700).r)
    (hit : (Seed2700.caps 12).Hits (rows roots c1 other 2700).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2700
      (.seed (.t0 2670 Shard2700to2701.row2700cap12.winding)) w := by
  let src : Fin charts.length := ⟨26, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨10, by rw [count]; decide⟩
  have source : ids src = 2700 := rfl
  have target : ids dst = 2670 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2700.caps 12).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2700to2701.row2700cap12_valid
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

/-- The published cap 26 of seed 2700 transfers into seed 2677 of the actual mixed atlas. -/
theorem cap26 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2700).r)
    (hit : (Seed2700.caps 26).Hits (rows roots c1 other 2700).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2700
      (.seed (.t0 2677 Shard2700to2701.row2700cap26.winding)) w := by
  let src : Fin charts.length := ⟨26, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨12, by rw [count]; decide⟩
  have source : ids src = 2700 := rfl
  have target : ids dst = 2677 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2700.caps 26).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2700to2701.row2700cap26_valid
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

/-- The published cap 27 of seed 2700 transfers into seed 2677 of the actual mixed atlas. -/
theorem cap27 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2700).r)
    (hit : (Seed2700.caps 27).Hits (rows roots c1 other 2700).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2700
      (.seed (.t0 2677 Shard2700to2701.row2700cap27.winding)) w := by
  let src : Fin charts.length := ⟨26, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨12, by rw [count]; decide⟩
  have source : ids src = 2700 := rfl
  have target : ids dst = 2677 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2700.caps 27).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2700to2701.row2700cap27_valid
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

/-- The published cap 29 of seed 2700 transfers into seed 2677 of the actual mixed atlas. -/
theorem cap29 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2700).r)
    (hit : (Seed2700.caps 29).Hits (rows roots c1 other 2700).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2700
      (.seed (.t0 2677 Shard2700to2701.row2700cap29.winding)) w := by
  let src : Fin charts.length := ⟨26, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨12, by rw [count]; decide⟩
  have source : ids src = 2700 := rfl
  have target : ids dst = 2677 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2700.caps 29).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2700to2701.row2700cap29_valid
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

/-- The published cap 35 of seed 2700 transfers into seed 2677 of the actual mixed atlas. -/
theorem cap35 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2700).r)
    (hit : (Seed2700.caps 35).Hits (rows roots c1 other 2700).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2700
      (.seed (.t0 2677 Shard2700to2701.row2700cap35.winding)) w := by
  let src : Fin charts.length := ⟨26, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨12, by rw [count]; decide⟩
  have source : ids src = 2700 := rfl
  have target : ids dst = 2677 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2700.caps 35).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2700to2701.row2700cap35_valid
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
#print axioms cap9
#print axioms cap10
#print axioms cap11
#print axioms cap12
#print axioms cap26
#print axioms cap27
#print axioms cap29
#print axioms cap35
run_cmd do
  for decl in [``cap1, ``cap9, ``cap10, ``cap11, ``cap12, ``cap26, ``cap27, ``cap29, ``cap35] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2700
