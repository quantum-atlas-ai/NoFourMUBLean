import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2726
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2726.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2726
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 1 of seed 2726 transfers into seed 2687 of the actual mixed atlas. -/
theorem cap1 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2726).r)
    (hit : (Seed2726.caps 1).Hits (rows roots c1 other 2726).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2726
      (.seed (.t0 2687 Shard2726to2727.row2726cap1.winding)) w := by
  let src : Fin charts.length := ⟨48, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨19, by rw [count]; decide⟩
  have source : ids src = 2726 := rfl
  have target : ids dst = 2687 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2726.caps 1).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2726to2727.row2726cap1_valid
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

/-- The published cap 3 of seed 2726 transfers into seed 2677 of the actual mixed atlas. -/
theorem cap3 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2726).r)
    (hit : (Seed2726.caps 3).Hits (rows roots c1 other 2726).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2726
      (.seed (.t0 2677 Shard2726to2727.row2726cap3.winding)) w := by
  let src : Fin charts.length := ⟨48, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨12, by rw [count]; decide⟩
  have source : ids src = 2726 := rfl
  have target : ids dst = 2677 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2726.caps 3).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2726to2727.row2726cap3_valid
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

/-- The published cap 10 of seed 2726 transfers into seed 2693 of the actual mixed atlas. -/
theorem cap10 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2726).r)
    (hit : (Seed2726.caps 10).Hits (rows roots c1 other 2726).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2726
      (.seed (.t0 2693 Shard2726to2727.row2726cap10.winding)) w := by
  let src : Fin charts.length := ⟨48, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨24, by rw [count]; decide⟩
  have source : ids src = 2726 := rfl
  have target : ids dst = 2693 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2726.caps 10).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2726to2727.row2726cap10_valid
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

/-- The published cap 15 of seed 2726 transfers into seed 2670 of the actual mixed atlas. -/
theorem cap15 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2726).r)
    (hit : (Seed2726.caps 15).Hits (rows roots c1 other 2726).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2726
      (.seed (.t0 2670 Shard2726to2727.row2726cap15.winding)) w := by
  let src : Fin charts.length := ⟨48, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨10, by rw [count]; decide⟩
  have source : ids src = 2726 := rfl
  have target : ids dst = 2670 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2726.caps 15).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2726to2727.row2726cap15_valid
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

/-- The published cap 43 of seed 2726 transfers into seed 2677 of the actual mixed atlas. -/
theorem cap43 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2726).r)
    (hit : (Seed2726.caps 43).Hits (rows roots c1 other 2726).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2726
      (.seed (.t0 2677 Shard2726to2727.row2726cap43.winding)) w := by
  let src : Fin charts.length := ⟨48, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨12, by rw [count]; decide⟩
  have source : ids src = 2726 := rfl
  have target : ids dst = 2677 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2726.caps 43).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2726to2727.row2726cap43_valid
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
#print axioms cap10
#print axioms cap15
#print axioms cap43
run_cmd do
  for decl in [``cap1, ``cap3, ``cap10, ``cap15, ``cap43] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2726
