import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2720
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2720.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2720
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 1 of seed 2720 transfers into seed 2688 of the actual mixed atlas. -/
theorem cap1 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2720).r)
    (hit : (Seed2720.caps 1).Hits (rows roots c1 other 2720).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2720
      (.seed (.t0 2688 Shard2720to2721.row2720cap1.winding)) w := by
  let src : Fin charts.length := ⟨42, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨20, by rw [count]; decide⟩
  have source : ids src = 2720 := rfl
  have target : ids dst = 2688 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2720.caps 1).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2720to2721.row2720cap1_valid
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

/-- The published cap 2 of seed 2720 transfers into seed 2670 of the actual mixed atlas. -/
theorem cap2 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2720).r)
    (hit : (Seed2720.caps 2).Hits (rows roots c1 other 2720).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2720
      (.seed (.t0 2670 Shard2720to2721.row2720cap2.winding)) w := by
  let src : Fin charts.length := ⟨42, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨10, by rw [count]; decide⟩
  have source : ids src = 2720 := rfl
  have target : ids dst = 2670 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2720.caps 2).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2720to2721.row2720cap2_valid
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

/-- The published cap 5 of seed 2720 transfers into seed 2679 of the actual mixed atlas. -/
theorem cap5 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2720).r)
    (hit : (Seed2720.caps 5).Hits (rows roots c1 other 2720).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2720
      (.seed (.t0 2679 Shard2720to2721.row2720cap5.winding)) w := by
  let src : Fin charts.length := ⟨42, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨14, by rw [count]; decide⟩
  have source : ids src = 2720 := rfl
  have target : ids dst = 2679 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2720.caps 5).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2720to2721.row2720cap5_valid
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
#print axioms cap5
run_cmd do
  for decl in [``cap1, ``cap2, ``cap5] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2720
