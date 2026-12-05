import MUB6Joint.Mixed.Group00FromCheckedRoots
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibDev.OpenQuestions.MUB6

/-- The original first-ball index is distinct from the four published Group00 indices. -/
theorem first_not_group00 : (0 : Fin 2775) ∉ Set.range published_id := by
  rintro ⟨i, hi⟩
  rw [published_ids] at hi
  have positive : ∀ j : Fin 4, (![2346, 2569, 2598, 2634] : Fin 4 → Fin 2775) j ≠ 0 := by
    decide +kernel
  exact positive i hi

/-- The original stage of the atlas supplies the first-ball certificate at zero. -/
def original_rows (first : SeedBallCert)
    (other : (j : Fin 2775) → j ≠ 0 → j ∉ Set.range published_id → SeedBallCert)
    (j : Fin 2775) (h : j ∉ Set.range published_id) : SeedBallCert :=
  if first_row : j = 0 then first else other j first_row h

/-- Assemble the first-ball certificate, the checked Group00 rows and the remaining original rows. -/
noncomputable def anchored_atlas (first : SeedBallCert) (roots : RootChecks) (c1 : ∀ i, Pilot.MatchedChart i)
    (other : (j : Fin 2775) → j ≠ 0 → j ∉ Set.range published_id → SeedBallCert) :
    Fin 2775 → Mixed.SeedBallCert :=
  atlas roots c1 (original_rows first other)

/-- The first-ball certificate is installed at its original index in the Group00 atlas. -/
theorem installed_first (first : SeedBallCert) (roots : RootChecks) (c1 : ∀ i, Pilot.MatchedChart i)
    (other : (j : Fin 2775) → j ≠ 0 → j ∉ Set.range published_id → SeedBallCert) :
    anchored_atlas first roots c1 other 0 = Mixed.SeedBallCert.ofOriginal first := by
  unfold anchored_atlas atlas
  rw [atlasRows_miss _ _ _ _ first_not_group00]
  change Mixed.SeedBallCert.ofOriginal
    (if h : (0 : Fin 2775) = 0 then first else other 0 h first_not_group00) =
      Mixed.SeedBallCert.ofOriginal first
  rw [dite_eq_left (rfl : (0 : Fin 2775) = 0)]

/-- The first-ball insertion preserves the four checked Group00 certificates. -/
theorem retained_group00 (first : SeedBallCert) (roots : RootChecks) (c1 : ∀ i, Pilot.MatchedChart i)
    (other : (j : Fin 2775) → j ≠ 0 → j ∉ Set.range published_id → SeedBallCert) (i : Fin 4) :
    anchored_atlas first roots c1 other (published_id i) = checked_row roots c1 i :=
  atlas_at_pilot roots c1 (original_rows first other) i

/-- The global certificate uses the original first ball as its anchor and the four checked Fourier rows
at their published positions. -/
theorem greatest_with_group00 (first : SeedBallCert) (radius : 0 ≤ first.r)
    (roots : RootChecks) (c1 : ∀ i, Pilot.MatchedChart i)
    (other : (j : Fin 2775) → j ≠ 0 → j ∉ Set.range published_id → SeedBallCert)
    (edge : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (anchored_atlas first roots c1 other) Mixed.noRecords edge j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (anchored_atlas first roots c1 other) Mixed.noRecords edge e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  refine Mixed.greatest_from_seed (anchored_atlas first roots c1 other) edge hs he 0 ?_ tao
  rw [installed_first]
  exact radius

#print axioms installed_first
#print axioms retained_group00
#print axioms greatest_with_group00

run_cmd do
  for target in #[``installed_first, ``retained_group00, ``greatest_with_group00] do
    for ax in ← Lean.collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{target} uses {ax}"

end MUB6Joint.MixedFourier.SourceTube
