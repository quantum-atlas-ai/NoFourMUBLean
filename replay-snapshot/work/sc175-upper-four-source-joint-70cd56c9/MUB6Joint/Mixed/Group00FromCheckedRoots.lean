import MUB6Joint.Mixed.AffineCertificate
import MUB6Joint.Mixed.FourPlacedFromRootChecks
import MUB6Joint.Mixed.Group00Charts
import MUB6Joint.Mixed.Group00PublishedIndices
import MUB6Joint.Mixed.FourierRows
import MUB6Joint.Mixed.SeedAnchor
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6.FourierSeedReuse (Witness)
open QatlibDev.OpenQuestions.MUB6

/-- Complete finite root coverage at the originally published SC175 data. -/
abbrev RootChecks : Prop :=
  ∀ c₁ ∈ L1, ∀ c₂ ∈ L2,
    ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408) c₁ c₂ L3 L4 L5 hs = true

/-- The proved SC175 exclusion applies to the exact witness of each chart. -/
theorem original_affine (roots : RootChecks) (i : Fin 4) : (Pilot.chart i).AffineExclusion := by
  unfold SourceRow.AffineExclusion
  rw [Pilot.entry_at]
  exact four_exclude_of_roots roots i

/-- Attach the corresponding local proof to each of the original four parameter charts. -/
noncomputable def checked_row (roots : RootChecks) (c1 : ∀ i, Pilot.MatchedChart i) (i : Fin 4) :
    Mixed.SeedBallCert :=
  (Pilot.chart i).ofAffine (original_affine roots i) (c1 i)

/-- Use the local SC175 proofs at the four published original atlas positions. -/
noncomputable def atlas (roots : RootChecks) (c1 : ∀ i, Pilot.MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert) :
    Fin 2775 → Mixed.SeedBallCert :=
  atlasRows published_id (checked_row roots c1) other

/-- Each published atlas index actually reads its own checked Fourier row. -/
theorem atlas_at_pilot (roots : RootChecks) (c1 : ∀ i, Pilot.MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert) (i : Fin 4) :
    atlas roots c1 other (published_id i) = checked_row roots c1 i :=
  atlasRows_hit published_id published_inj (checked_row roots c1) other i

private theorem row_radius (roots : RootChecks) (c1 : ∀ i, Pilot.MatchedChart i) (i : Fin 4) :
    0 ≤ (checked_row roots c1 i).r := by
  change 0 ≤ ((Pilot.chart i).entry.2.val.radius : ℝ)
  have h := (Pilot.chart i).entry.2.property
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact_mod_cast h.2.1

/-- The global coverage theorem consumes the local exclusions at all four
original positions once the finite roots and chart and boundary fields are supplied. -/
theorem greatest_from_roots (roots : RootChecks) (c1 : ∀ i, Pilot.MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert)
    (edge : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (atlas roots c1 other) Mixed.noRecords edge j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (atlas roots c1 other) Mixed.noRecords edge e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  have radius : 0 ≤ (atlas roots c1 other (published_id 0)).r :=
    (atlas_at_pilot roots c1 other 0).symm ▸ row_radius roots c1 0
  exact Mixed.greatest_from_seed (atlas roots c1 other) edge hs he (published_id 0) radius tao

#print axioms original_affine
#print axioms atlas_at_pilot
#print axioms greatest_from_roots
run_cmd do
  for decl in [``original_affine, ``atlas_at_pilot, ``greatest_from_roots] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
