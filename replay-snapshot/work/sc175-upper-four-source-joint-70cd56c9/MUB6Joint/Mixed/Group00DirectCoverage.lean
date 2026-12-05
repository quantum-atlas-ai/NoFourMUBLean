import MUB6Joint.Mixed.CheckedGroup00SC175
import MUB6Joint.Mixed.Group00PublishedIndices
import MUB6Joint.Mixed.FourierRows
import MUB6Joint.Mixed.SeedAnchor
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibDev.OpenQuestions.MUB6
open QatlibOpenQuestions.MUB6.FourierSeedReuse (Witness)

/-- Replace each original Fourier slot with its checked SC175 exclusion clause. -/
noncomputable def direct_rows
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert) :
    Fin 2775 → Mixed.SeedBallCert :=
  atlasRows published_id group00_excludes_row other

/-- At every original Group00 index, the global atlas reads the proved SC175 row. -/
theorem direct_at_fourier
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert) (i : Fin 4) :
    direct_rows other (published_id i) = group00_excludes_row i :=
  atlasRows_hit published_id published_inj group00_excludes_row other i

/-- The original atlas keeps the Stage C row at each index outside Group00. -/
theorem direct_at_other
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert)
    (j : Fin 2775) (not_fourier : j ∉ Set.range published_id) :
    direct_rows other j = Mixed.SeedBallCert.ofOriginal (other j not_fourier) :=
  atlasRows_miss published_id group00_excludes_row other j not_fourier

/-- The original Group00 chart has nonnegative radius at its published index. -/
private theorem seed_radius (i : Fin 4) : 0 ≤ (group00_excludes_row i).r := by
  let a := Pilot.chart i
  change 0 ≤ (a.entry.2.val.radius : ℝ)
  have checked := a.entry.2.property
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact_mod_cast checked.2.1

/-- The global coverage consumer uses the four original physical SC175 rows. -/
theorem greatest_with_sc175
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert)
    (edge : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (direct_rows other) Mixed.noRecords edge j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (direct_rows other) Mixed.noRecords edge e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  have radius : 0 ≤ (direct_rows other (published_id 0)).r := by
    rw [direct_at_fourier]
    exact seed_radius 0
  exact Mixed.greatest_from_seed (direct_rows other) edge hs he (published_id 0) radius tao

#print axioms greatest_with_sc175
run_cmd do
  for decl in [``direct_at_fourier, ``direct_at_other, ``greatest_with_sc175] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
