import MUB6Joint.Mixed.ChartT0AtAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierT0.Seed2708
import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2708.Tables
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.Checked97.Transfers2708
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
variable (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The published cap 5 of seed 2708 transfers into seed 2711 of the actual mixed atlas. -/
theorem cap5 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2708).r)
    (hit : (Seed2708.caps 5).Hits (rows roots c1 other 2708).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2708
      (.seed (.t0 2711 Shard2708to2709.row2708cap5.winding)) w := by
  let src : Fin charts.length := ⟨31, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨33, by rw [count]; decide⟩
  have source : ids src = 2708 := rfl
  have target : ids dst = 2711 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2708.caps 5).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2708to2709.row2708cap5_valid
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

/-- The published cap 7 of seed 2708 transfers into seed 2721 of the actual mixed atlas. -/
theorem cap7 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2708).r)
    (hit : (Seed2708.caps 7).Hits (rows roots c1 other 2708).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2708
      (.seed (.t0 2721 Shard2708to2709.row2708cap7.winding)) w := by
  let src : Fin charts.length := ⟨31, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨43, by rw [count]; decide⟩
  have source : ids src = 2708 := rfl
  have target : ids dst = 2721 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2708.caps 7).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2708to2709.row2708cap7_valid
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

/-- The published cap 8 of seed 2708 transfers into seed 2657 of the actual mixed atlas. -/
theorem cap8 {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows roots c1 other 2708).r)
    (hit : (Seed2708.caps 8).Hits (rows roots c1 other 2708).r w) :
    SeedTargetEHolds (rows roots c1 other) Mixed.noRecords E 2708
      (.seed (.t0 2657 Shard2708to2709.row2708cap8.winding)) w := by
  let src : Fin charts.length := ⟨31, by rw [count]; decide⟩
  let dst : Fin charts.length := ⟨6, by rw [count]; decide⟩
  have source : ids src = 2708 := rfl
  have target : ids dst = 2657 := rfl
  have srcSphere : wnorm w = (rows roots c1 other (ids src)).r := by
    simpa only [source] using sphere
  have srcHit : (Seed2708.caps 8).Hits (rows roots c1 other (ids src)).r w := by
    simpa only [source] using hit
  rw [← source, ← target]
  refine AffineCaps.t0_holds _ E Shard2708to2709.row2708cap8_valid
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

#print axioms cap5
#print axioms cap7
#print axioms cap8
run_cmd do
  for decl in [``cap5, ``cap7, ``cap8] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.MixedFourier.Checked97.Transfers2708
