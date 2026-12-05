import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2690
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2690.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2690
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 2 of seed 2690 transfers into seed 2656 of the actual mixed atlas. -/
theorem cap2 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2690).r)
    (hit : (Seed2690.caps 2).Hits (rows roots c1 other 2690).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2690
      (.seed (.t0 2656 Shard2690to2691.row2690cap2.winding)) w := by
  let src : Fin charts.length := ⟨22, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨5, by rw [count]; decide⟩
  have source : ids src = 2690 := rfl
  have target : ids dst = 2656 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2690.caps 2).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2690to2691.row2690cap2_valid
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

/-- The published cap 4 of seed 2690 transfers into seed 2701 of the actual mixed atlas. -/
theorem cap4 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2690).r)
    (hit : (Seed2690.caps 4).Hits (rows roots c1 other 2690).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2690
      (.seed (.t0 2701 Shard2690to2691.row2690cap4.winding)) w := by
  let src : Fin charts.length := ⟨22, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨27, by rw [count]; decide⟩
  have source : ids src = 2690 := rfl
  have target : ids dst = 2701 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2690.caps 4).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2690to2691.row2690cap4_valid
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

/-- The published cap 6 of seed 2690 transfers into seed 2634 of the actual mixed atlas. -/
theorem cap6 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2690).r)
    (hit : (Seed2690.caps 6).Hits (rows roots c1 other 2690).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2690
      (.seed (.t0 2634 Shard2690to2691.row2690cap6.winding)) w := by
  let src : Fin charts.length := ⟨22, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨3, by rw [count]; decide⟩
  have source : ids src = 2690 := rfl
  have target : ids dst = 2634 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2690.caps 6).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2690to2691.row2690cap6_valid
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

/-- The published cap 7 of seed 2690 transfers into seed 2683 of the actual mixed atlas. -/
theorem cap7 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2690).r)
    (hit : (Seed2690.caps 7).Hits (rows roots c1 other 2690).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2690
      (.seed (.t0 2683 Shard2690to2691.row2690cap7.winding)) w := by
  let src : Fin charts.length := ⟨22, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨17, by rw [count]; decide⟩
  have source : ids src = 2690 := rfl
  have target : ids dst = 2683 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2690.caps 7).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2690to2691.row2690cap7_valid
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

/-- The published cap 13 of seed 2690 transfers into seed 2725 of the actual mixed atlas. -/
theorem cap13 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2690).r)
    (hit : (Seed2690.caps 13).Hits (rows roots c1 other 2690).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2690
      (.seed (.t0 2725 Shard2690to2691.row2690cap13.winding)) w := by
  let src : Fin charts.length := ⟨22, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨47, by rw [count]; decide⟩
  have source : ids src = 2690 := rfl
  have target : ids dst = 2725 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2690.caps 13).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2690to2691.row2690cap13_valid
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

/-- The published cap 17 of seed 2690 transfers into seed 2722 of the actual mixed atlas. -/
theorem cap17 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2690).r)
    (hit : (Seed2690.caps 17).Hits (rows roots c1 other 2690).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2690
      (.seed (.t0 2722 Shard2690to2691.row2690cap17.winding)) w := by
  let src : Fin charts.length := ⟨22, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨44, by rw [count]; decide⟩
  have source : ids src = 2690 := rfl
  have target : ids dst = 2722 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2690.caps 17).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2690to2691.row2690cap17_valid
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

/-- The published cap 24 of seed 2690 transfers into seed 2728 of the actual mixed atlas. -/
theorem cap24 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2690).r)
    (hit : (Seed2690.caps 24).Hits (rows roots c1 other 2690).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2690
      (.seed (.t0 2728 Shard2690to2691.row2690cap24.winding)) w := by
  let src : Fin charts.length := ⟨22, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨50, by rw [count]; decide⟩
  have source : ids src = 2690 := rfl
  have target : ids dst = 2728 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2690.caps 24).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2690to2691.row2690cap24_valid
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

/-- The published cap 46 of seed 2690 transfers into seed 2656 of the actual mixed atlas. -/
theorem cap46 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2690).r)
    (hit : (Seed2690.caps 46).Hits (rows roots c1 other 2690).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2690
      (.seed (.t0 2656 Shard2690to2691.row2690cap46.winding)) w := by
  let src : Fin charts.length := ⟨22, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨5, by rw [count]; decide⟩
  have source : ids src = 2690 := rfl
  have target : ids dst = 2656 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2690.caps 46).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2690to2691.row2690cap46_valid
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

/-- The published cap 65 of seed 2690 transfers into seed 2725 of the actual mixed atlas. -/
theorem cap65 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2690).r)
    (hit : (Seed2690.caps 65).Hits (rows roots c1 other 2690).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2690
      (.seed (.t0 2725 Shard2690to2691.row2690cap65.winding)) w := by
  let src : Fin charts.length := ⟨22, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨47, by rw [count]; decide⟩
  have source : ids src = 2690 := rfl
  have target : ids dst = 2725 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2690.caps 65).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2690to2691.row2690cap65_valid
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
#print axioms cap4
#print axioms cap6
#print axioms cap7
#print axioms cap13
#print axioms cap17
#print axioms cap24
#print axioms cap46
#print axioms cap65
run_cmd do
  for decl in [``cap2, ``cap4, ``cap6, ``cap7, ``cap13, ``cap17, ``cap24, ``cap46, ``cap65] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2690
