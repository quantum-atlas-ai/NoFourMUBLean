import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2687
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2687.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2687
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 0 of seed 2687 transfers into seed 2726 of the actual mixed atlas. -/
theorem cap0 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2687).r)
    (hit : (Seed2687.caps 0).Hits (rows roots c1 other 2687).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2687
      (.seed (.t0 2726 Shard2687to2688.row2687cap0.winding)) w := by
  let src : Fin charts.length := ⟨19, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨48, by rw [count]; decide⟩
  have source : ids src = 2687 := rfl
  have target : ids dst = 2726 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2687.caps 0).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2687to2688.row2687cap0_valid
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

/-- The published cap 1 of seed 2687 transfers into seed 2670 of the actual mixed atlas. -/
theorem cap1 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2687).r)
    (hit : (Seed2687.caps 1).Hits (rows roots c1 other 2687).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2687
      (.seed (.t0 2670 Shard2687to2688.row2687cap1.winding)) w := by
  let src : Fin charts.length := ⟨19, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨10, by rw [count]; decide⟩
  have source : ids src = 2687 := rfl
  have target : ids dst = 2670 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2687.caps 1).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2687to2688.row2687cap1_valid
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

/-- The published cap 2 of seed 2687 transfers into seed 2693 of the actual mixed atlas. -/
theorem cap2 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2687).r)
    (hit : (Seed2687.caps 2).Hits (rows roots c1 other 2687).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2687
      (.seed (.t0 2693 Shard2687to2688.row2687cap2.winding)) w := by
  let src : Fin charts.length := ⟨19, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨24, by rw [count]; decide⟩
  have source : ids src = 2687 := rfl
  have target : ids dst = 2693 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2687.caps 2).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2687to2688.row2687cap2_valid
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

/-- The published cap 8 of seed 2687 transfers into seed 2677 of the actual mixed atlas. -/
theorem cap8 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2687).r)
    (hit : (Seed2687.caps 8).Hits (rows roots c1 other 2687).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2687
      (.seed (.t0 2677 Shard2687to2688.row2687cap8.winding)) w := by
  let src : Fin charts.length := ⟨19, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨12, by rw [count]; decide⟩
  have source : ids src = 2687 := rfl
  have target : ids dst = 2677 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2687.caps 8).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2687to2688.row2687cap8_valid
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

/-- The published cap 31 of seed 2687 transfers into seed 2679 of the actual mixed atlas. -/
theorem cap31 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2687).r)
    (hit : (Seed2687.caps 31).Hits (rows roots c1 other 2687).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2687
      (.seed (.t0 2679 Shard2687to2688.row2687cap31.winding)) w := by
  let src : Fin charts.length := ⟨19, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨14, by rw [count]; decide⟩
  have source : ids src = 2687 := rfl
  have target : ids dst = 2679 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2687.caps 31).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2687to2688.row2687cap31_valid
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

/-- The published cap 42 of seed 2687 transfers into seed 2726 of the actual mixed atlas. -/
theorem cap42 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2687).r)
    (hit : (Seed2687.caps 42).Hits (rows roots c1 other 2687).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2687
      (.seed (.t0 2726 Shard2687to2688.row2687cap42.winding)) w := by
  let src : Fin charts.length := ⟨19, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨48, by rw [count]; decide⟩
  have source : ids src = 2687 := rfl
  have target : ids dst = 2726 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2687.caps 42).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2687to2688.row2687cap42_valid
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

/-- The published cap 56 of seed 2687 transfers into seed 2693 of the actual mixed atlas. -/
theorem cap56 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2687).r)
    (hit : (Seed2687.caps 56).Hits (rows roots c1 other 2687).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2687
      (.seed (.t0 2693 Shard2687to2688.row2687cap56.winding)) w := by
  let src : Fin charts.length := ⟨19, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨24, by rw [count]; decide⟩
  have source : ids src = 2687 := rfl
  have target : ids dst = 2693 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2687.caps 56).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2687to2688.row2687cap56_valid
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

/-- The published cap 82 of seed 2687 transfers into seed 2670 of the actual mixed atlas. -/
theorem cap82 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2687).r)
    (hit : (Seed2687.caps 82).Hits (rows roots c1 other 2687).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2687
      (.seed (.t0 2670 Shard2687to2688.row2687cap82.winding)) w := by
  let src : Fin charts.length := ⟨19, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨10, by rw [count]; decide⟩
  have source : ids src = 2687 := rfl
  have target : ids dst = 2670 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2687.caps 82).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2687to2688.row2687cap82_valid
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
#print axioms cap8
#print axioms cap31
#print axioms cap42
#print axioms cap56
#print axioms cap82
run_cmd do
  for decl in [``cap0, ``cap1, ``cap2, ``cap8, ``cap31, ``cap42, ``cap56, ``cap82] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2687
