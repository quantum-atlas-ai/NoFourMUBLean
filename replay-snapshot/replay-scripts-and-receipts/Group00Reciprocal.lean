import MUB6Joint.Mixed.Group00Coverage
import MUB6Joint.Mixed.Group00T0
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.Pilot
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

/-- Original cap 11 of seed 2346 lands strictly inside the installed seed 2598. -/
theorem cap2346to2598 (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows x c1 other (ids 0)).r)
    (hit : (Generated.Seed2346.caps 11).Hits (rows x c1 other (ids 0)).r w) :
    SeedTargetEHolds (rows x c1 other) Mixed.noRecords E (ids 0)
      (.seed (.t0 (ids 2) Shard2346to2347.row2346cap11.winding)) w := by
  change (rows x c1 other (ids 2)).o = (rows x c1 other (ids 0)).o ∧
    ∃ u, wnorm u < (rows x c1 other (ids 2)).r ∧
      (rows x c1 other (ids 2)).θ u = (rows x c1 other (ids 0)).θ w + (2 * Real.pi) • fun k => (Shard2346to2347.row2346cap11.winding k : ℝ)
  simp only [rows_at_fourier] at sphere hit ⊢
  obtain ⟨u, interior, phase⟩ := AffineCaps.interiors 0 (w := w) sphere hit
  refine ⟨rfl, u, interior, ?_⟩
  funext k
  exact phase k

/-- Original cap 4 of seed 2598 lands strictly inside the installed seed 2346. -/
theorem cap2598to2346 (x : XExclusion (7/40)) (c1 : ∀ i, MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) {w : Fin 4 → ℝ}
    (sphere : wnorm w = (rows x c1 other (ids 2)).r)
    (hit : (Generated.Seed2598.caps 4).Hits (rows x c1 other (ids 2)).r w) :
    SeedTargetEHolds (rows x c1 other) Mixed.noRecords E (ids 2)
      (.seed (.t0 (ids 0) Shard2598to2599.row2598cap4.winding)) w := by
  change (rows x c1 other (ids 0)).o = (rows x c1 other (ids 2)).o ∧
    ∃ u, wnorm u < (rows x c1 other (ids 0)).r ∧
      (rows x c1 other (ids 0)).θ u = (rows x c1 other (ids 2)).θ w + (2 * Real.pi) • fun k => (Shard2598to2599.row2598cap4.winding k : ℝ)
  simp only [rows_at_fourier] at sphere hit ⊢
  obtain ⟨u, interior, phase⟩ := AffineCaps.interiors 5 (w := w) sphere hit
  refine ⟨rfl, u, interior, ?_⟩
  funext k
  exact phase k

#print axioms cap2346to2598
#print axioms cap2598to2346
run_cmd do
  for decl in #[``cap2346to2598, ``cap2598to2346] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier.Pilot
