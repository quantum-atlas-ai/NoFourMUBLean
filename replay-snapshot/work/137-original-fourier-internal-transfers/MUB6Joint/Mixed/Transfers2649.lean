import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2649
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2649.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2649
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 11 of seed 2649 transfers into seed 2716 of the actual mixed atlas. -/
theorem cap11 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2649).r)
    (hit : (Seed2649.caps 11).Hits (rows roots c1 other 2649).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2649
      (.seed (.t0 2716 Shard2649to2650.row2649cap11.winding)) w := by
  let src : Fin charts.length := ⟨4, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨38, by rw [count]; decide⟩
  have source : ids src = 2649 := rfl
  have target : ids dst = 2716 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2649.caps 11).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2649to2650.row2649cap11_valid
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

/-- The published cap 27 of seed 2649 transfers into seed 2714 of the actual mixed atlas. -/
theorem cap27 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2649).r)
    (hit : (Seed2649.caps 27).Hits (rows roots c1 other 2649).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2649
      (.seed (.t0 2714 Shard2649to2650.row2649cap27.winding)) w := by
  let src : Fin charts.length := ⟨4, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨36, by rw [count]; decide⟩
  have source : ids src = 2649 := rfl
  have target : ids dst = 2714 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2649.caps 27).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2649to2650.row2649cap27_valid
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

/-- The published cap 108 of seed 2649 transfers into seed 2716 of the actual mixed atlas. -/
theorem cap108 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2649).r)
    (hit : (Seed2649.caps 108).Hits (rows roots c1 other 2649).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2649
      (.seed (.t0 2716 Shard2649to2650.row2649cap108.winding)) w := by
  let src : Fin charts.length := ⟨4, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨38, by rw [count]; decide⟩
  have source : ids src = 2649 := rfl
  have target : ids dst = 2716 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2649.caps 108).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2649to2650.row2649cap108_valid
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

#print axioms cap11
#print axioms cap27
#print axioms cap108
run_cmd do
  for decl in [``cap11, ``cap27, ``cap108] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2649
