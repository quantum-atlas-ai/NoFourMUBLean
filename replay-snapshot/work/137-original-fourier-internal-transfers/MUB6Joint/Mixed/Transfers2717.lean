import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2717
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2717.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2717
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 2 of seed 2717 transfers into seed 2719 of the actual mixed atlas. -/
theorem cap2 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2717).r)
    (hit : (Seed2717.caps 2).Hits (rows roots c1 other 2717).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2717
      (.seed (.t0 2719 Shard2717to2718.row2717cap2.winding)) w := by
  let src : Fin charts.length := ⟨39, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨41, by rw [count]; decide⟩
  have source : ids src = 2717 := rfl
  have target : ids dst = 2719 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2717.caps 2).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2717to2718.row2717cap2_valid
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

/-- The published cap 4 of seed 2717 transfers into seed 2683 of the actual mixed atlas. -/
theorem cap4 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2717).r)
    (hit : (Seed2717.caps 4).Hits (rows roots c1 other 2717).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2717
      (.seed (.t0 2683 Shard2717to2718.row2717cap4.winding)) w := by
  let src : Fin charts.length := ⟨39, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨17, by rw [count]; decide⟩
  have source : ids src = 2717 := rfl
  have target : ids dst = 2683 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2717.caps 4).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2717to2718.row2717cap4_valid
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

/-- The published cap 9 of seed 2717 transfers into seed 2722 of the actual mixed atlas. -/
theorem cap9 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2717).r)
    (hit : (Seed2717.caps 9).Hits (rows roots c1 other 2717).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2717
      (.seed (.t0 2722 Shard2717to2718.row2717cap9.winding)) w := by
  let src : Fin charts.length := ⟨39, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨44, by rw [count]; decide⟩
  have source : ids src = 2717 := rfl
  have target : ids dst = 2722 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2717.caps 9).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2717to2718.row2717cap9_valid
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

/-- The published cap 12 of seed 2717 transfers into seed 2689 of the actual mixed atlas. -/
theorem cap12 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2717).r)
    (hit : (Seed2717.caps 12).Hits (rows roots c1 other 2717).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2717
      (.seed (.t0 2689 Shard2717to2718.row2717cap12.winding)) w := by
  let src : Fin charts.length := ⟨39, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨21, by rw [count]; decide⟩
  have source : ids src = 2717 := rfl
  have target : ids dst = 2689 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2717.caps 12).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2717to2718.row2717cap12_valid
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

/-- The published cap 15 of seed 2717 transfers into seed 2634 of the actual mixed atlas. -/
theorem cap15 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2717).r)
    (hit : (Seed2717.caps 15).Hits (rows roots c1 other 2717).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2717
      (.seed (.t0 2634 Shard2717to2718.row2717cap15.winding)) w := by
  let src : Fin charts.length := ⟨39, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨3, by rw [count]; decide⟩
  have source : ids src = 2717 := rfl
  have target : ids dst = 2634 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2717.caps 15).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2717to2718.row2717cap15_valid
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
#print axioms cap9
#print axioms cap12
#print axioms cap15
run_cmd do
  for decl in [``cap2, ``cap4, ``cap9, ``cap12, ``cap15] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2717
