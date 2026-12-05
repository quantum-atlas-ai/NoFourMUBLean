import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2679
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2679.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2679
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 0 of seed 2679 transfers into seed 2670 of the actual mixed atlas. -/
theorem cap0 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2679).r)
    (hit : (Seed2679.caps 0).Hits (rows roots c1 other 2679).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2679
      (.seed (.t0 2670 Shard2679to2680.row2679cap0.winding)) w := by
  let src : Fin charts.length := ⟨14, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨10, by rw [count]; decide⟩
  have source : ids src = 2679 := rfl
  have target : ids dst = 2670 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2679.caps 0).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2679to2680.row2679cap0_valid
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

/-- The published cap 3 of seed 2679 transfers into seed 2693 of the actual mixed atlas. -/
theorem cap3 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2679).r)
    (hit : (Seed2679.caps 3).Hits (rows roots c1 other 2679).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2679
      (.seed (.t0 2693 Shard2679to2680.row2679cap3.winding)) w := by
  let src : Fin charts.length := ⟨14, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨24, by rw [count]; decide⟩
  have source : ids src = 2679 := rfl
  have target : ids dst = 2693 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2679.caps 3).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2679to2680.row2679cap3_valid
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

/-- The published cap 4 of seed 2679 transfers into seed 2598 of the actual mixed atlas. -/
theorem cap4 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2679).r)
    (hit : (Seed2679.caps 4).Hits (rows roots c1 other 2679).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2679
      (.seed (.t0 2598 Shard2679to2680.row2679cap4.winding)) w := by
  let src : Fin charts.length := ⟨14, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨2, by rw [count]; decide⟩
  have source : ids src = 2679 := rfl
  have target : ids dst = 2598 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2679.caps 4).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2679to2680.row2679cap4_valid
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

/-- The published cap 5 of seed 2679 transfers into seed 2688 of the actual mixed atlas. -/
theorem cap5 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2679).r)
    (hit : (Seed2679.caps 5).Hits (rows roots c1 other 2679).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2679
      (.seed (.t0 2688 Shard2679to2680.row2679cap5.winding)) w := by
  let src : Fin charts.length := ⟨14, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨20, by rw [count]; decide⟩
  have source : ids src = 2679 := rfl
  have target : ids dst = 2688 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2679.caps 5).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2679to2680.row2679cap5_valid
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

/-- The published cap 6 of seed 2679 transfers into seed 2687 of the actual mixed atlas. -/
theorem cap6 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2679).r)
    (hit : (Seed2679.caps 6).Hits (rows roots c1 other 2679).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2679
      (.seed (.t0 2687 Shard2679to2680.row2679cap6.winding)) w := by
  let src : Fin charts.length := ⟨14, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨19, by rw [count]; decide⟩
  have source : ids src = 2679 := rfl
  have target : ids dst = 2687 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2679.caps 6).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2679to2680.row2679cap6_valid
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

/-- The published cap 30 of seed 2679 transfers into seed 2670 of the actual mixed atlas. -/
theorem cap30 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2679).r)
    (hit : (Seed2679.caps 30).Hits (rows roots c1 other 2679).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2679
      (.seed (.t0 2670 Shard2679to2680.row2679cap30.winding)) w := by
  let src : Fin charts.length := ⟨14, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨10, by rw [count]; decide⟩
  have source : ids src = 2679 := rfl
  have target : ids dst = 2670 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2679.caps 30).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2679to2680.row2679cap30_valid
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
#print axioms cap3
#print axioms cap4
#print axioms cap5
#print axioms cap6
#print axioms cap30
run_cmd do
  for decl in [``cap0, ``cap3, ``cap4, ``cap5, ``cap6, ``cap30] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2679
