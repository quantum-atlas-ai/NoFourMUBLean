import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2656
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2656.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2656
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 0 of seed 2656 transfers into seed 2701 of the actual mixed atlas. -/
theorem cap0 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2656).r)
    (hit : (Seed2656.caps 0).Hits (rows roots c1 other 2656).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2656
      (.seed (.t0 2701 Shard2656to2657.row2656cap0.winding)) w := by
  let src : Fin charts.length := ⟨5, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨27, by rw [count]; decide⟩
  have source : ids src = 2656 := rfl
  have target : ids dst = 2701 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2656.caps 0).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2656to2657.row2656cap0_valid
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

/-- The published cap 1 of seed 2656 transfers into seed 2634 of the actual mixed atlas. -/
theorem cap1 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2656).r)
    (hit : (Seed2656.caps 1).Hits (rows roots c1 other 2656).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2656
      (.seed (.t0 2634 Shard2656to2657.row2656cap1.winding)) w := by
  let src : Fin charts.length := ⟨5, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨3, by rw [count]; decide⟩
  have source : ids src = 2656 := rfl
  have target : ids dst = 2634 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2656.caps 1).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2656to2657.row2656cap1_valid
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

/-- The published cap 2 of seed 2656 transfers into seed 2690 of the actual mixed atlas. -/
theorem cap2 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2656).r)
    (hit : (Seed2656.caps 2).Hits (rows roots c1 other 2656).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2656
      (.seed (.t0 2690 Shard2656to2657.row2656cap2.winding)) w := by
  let src : Fin charts.length := ⟨5, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨22, by rw [count]; decide⟩
  have source : ids src = 2656 := rfl
  have target : ids dst = 2690 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2656.caps 2).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2656to2657.row2656cap2_valid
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

/-- The published cap 4 of seed 2656 transfers into seed 2666 of the actual mixed atlas. -/
theorem cap4 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2656).r)
    (hit : (Seed2656.caps 4).Hits (rows roots c1 other 2656).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2656
      (.seed (.t0 2666 Shard2656to2657.row2656cap4.winding)) w := by
  let src : Fin charts.length := ⟨5, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨8, by rw [count]; decide⟩
  have source : ids src = 2656 := rfl
  have target : ids dst = 2666 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2656.caps 4).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2656to2657.row2656cap4_valid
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

/-- The published cap 8 of seed 2656 transfers into seed 2683 of the actual mixed atlas. -/
theorem cap8 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2656).r)
    (hit : (Seed2656.caps 8).Hits (rows roots c1 other 2656).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2656
      (.seed (.t0 2683 Shard2656to2657.row2656cap8.winding)) w := by
  let src : Fin charts.length := ⟨5, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨17, by rw [count]; decide⟩
  have source : ids src = 2656 := rfl
  have target : ids dst = 2683 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2656.caps 8).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2656to2657.row2656cap8_valid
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

/-- The published cap 32 of seed 2656 transfers into seed 2666 of the actual mixed atlas. -/
theorem cap32 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2656).r)
    (hit : (Seed2656.caps 32).Hits (rows roots c1 other 2656).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2656
      (.seed (.t0 2666 Shard2656to2657.row2656cap32.winding)) w := by
  let src : Fin charts.length := ⟨5, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨8, by rw [count]; decide⟩
  have source : ids src = 2656 := rfl
  have target : ids dst = 2666 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2656.caps 32).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2656to2657.row2656cap32_valid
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
#print axioms cap32
run_cmd do
  for decl in [``cap0, ``cap1, ``cap2, ``cap4, ``cap8, ``cap32] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2656
