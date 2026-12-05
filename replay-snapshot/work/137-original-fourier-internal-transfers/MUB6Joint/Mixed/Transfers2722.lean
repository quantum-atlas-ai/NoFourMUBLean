import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2722
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2722.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2722
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 1 of seed 2722 transfers into seed 2683 of the actual mixed atlas. -/
theorem cap1 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2722).r)
    (hit : (Seed2722.caps 1).Hits (rows roots c1 other 2722).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2722
      (.seed (.t0 2683 Shard2722to2723.row2722cap1.winding)) w := by
  let src : Fin charts.length := ⟨44, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨17, by rw [count]; decide⟩
  have source : ids src = 2722 := rfl
  have target : ids dst = 2683 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2722.caps 1).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2722to2723.row2722cap1_valid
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

/-- The published cap 3 of seed 2722 transfers into seed 2717 of the actual mixed atlas. -/
theorem cap3 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2722).r)
    (hit : (Seed2722.caps 3).Hits (rows roots c1 other 2722).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2722
      (.seed (.t0 2717 Shard2722to2723.row2722cap3.winding)) w := by
  let src : Fin charts.length := ⟨44, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨39, by rw [count]; decide⟩
  have source : ids src = 2722 := rfl
  have target : ids dst = 2717 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2722.caps 3).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2722to2723.row2722cap3_valid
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

/-- The published cap 4 of seed 2722 transfers into seed 2689 of the actual mixed atlas. -/
theorem cap4 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2722).r)
    (hit : (Seed2722.caps 4).Hits (rows roots c1 other 2722).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2722
      (.seed (.t0 2689 Shard2722to2723.row2722cap4.winding)) w := by
  let src : Fin charts.length := ⟨44, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨21, by rw [count]; decide⟩
  have source : ids src = 2722 := rfl
  have target : ids dst = 2689 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2722.caps 4).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2722to2723.row2722cap4_valid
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

/-- The published cap 9 of seed 2722 transfers into seed 2690 of the actual mixed atlas. -/
theorem cap9 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2722).r)
    (hit : (Seed2722.caps 9).Hits (rows roots c1 other 2722).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2722
      (.seed (.t0 2690 Shard2722to2723.row2722cap9.winding)) w := by
  let src : Fin charts.length := ⟨44, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨22, by rw [count]; decide⟩
  have source : ids src = 2722 := rfl
  have target : ids dst = 2690 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2722.caps 9).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2722to2723.row2722cap9_valid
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

/-- The published cap 11 of seed 2722 transfers into seed 2634 of the actual mixed atlas. -/
theorem cap11 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2722).r)
    (hit : (Seed2722.caps 11).Hits (rows roots c1 other 2722).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2722
      (.seed (.t0 2634 Shard2722to2723.row2722cap11.winding)) w := by
  let src : Fin charts.length := ⟨44, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨3, by rw [count]; decide⟩
  have source : ids src = 2722 := rfl
  have target : ids dst = 2634 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2722.caps 11).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2722to2723.row2722cap11_valid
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
#print axioms cap3
#print axioms cap4
#print axioms cap9
#print axioms cap11
run_cmd do
  for decl in [``cap1, ``cap3, ``cap4, ``cap9, ``cap11] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2722
