import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2666
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2666.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2666
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 1 of seed 2666 transfers into seed 2656 of the actual mixed atlas. -/
theorem cap1 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2666).r)
    (hit : (Seed2666.caps 1).Hits (rows roots c1 other 2666).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2666
      (.seed (.t0 2656 Shard2666to2667.row2666cap1.winding)) w := by
  let src : Fin charts.length := ⟨8, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨5, by rw [count]; decide⟩
  have source : ids src = 2666 := rfl
  have target : ids dst = 2656 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2666.caps 1).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2666to2667.row2666cap1_valid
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

/-- The published cap 2 of seed 2666 transfers into seed 2634 of the actual mixed atlas. -/
theorem cap2 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2666).r)
    (hit : (Seed2666.caps 2).Hits (rows roots c1 other 2666).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2666
      (.seed (.t0 2634 Shard2666to2667.row2666cap2.winding)) w := by
  let src : Fin charts.length := ⟨8, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨3, by rw [count]; decide⟩
  have source : ids src = 2666 := rfl
  have target : ids dst = 2634 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2666.caps 2).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2666to2667.row2666cap2_valid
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

/-- The published cap 37 of seed 2666 transfers into seed 2634 of the actual mixed atlas. -/
theorem cap37 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2666).r)
    (hit : (Seed2666.caps 37).Hits (rows roots c1 other 2666).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2666
      (.seed (.t0 2634 Shard2666to2667.row2666cap37.winding)) w := by
  let src : Fin charts.length := ⟨8, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨3, by rw [count]; decide⟩
  have source : ids src = 2666 := rfl
  have target : ids dst = 2634 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2666.caps 37).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2666to2667.row2666cap37_valid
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

/-- The published cap 50 of seed 2666 transfers into seed 2634 of the actual mixed atlas. -/
theorem cap50 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2666).r)
    (hit : (Seed2666.caps 50).Hits (rows roots c1 other 2666).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2666
      (.seed (.t0 2634 Shard2666to2667.row2666cap50.winding)) w := by
  let src : Fin charts.length := ⟨8, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨3, by rw [count]; decide⟩
  have source : ids src = 2666 := rfl
  have target : ids dst = 2634 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2666.caps 50).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2666to2667.row2666cap50_valid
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
#print axioms cap37
#print axioms cap50
run_cmd do
  for decl in [``cap1, ``cap2, ``cap37, ``cap50] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2666
