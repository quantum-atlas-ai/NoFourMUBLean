import MUB6Joint.Mixed.FourPlacedFromRootChecks
import MUB6Joint.Mixed.Group00Charts
import MUB6Joint.Mixed.AffineCertificate
import MUB6Joint.Mixed.Group00PublishedIndices
import MUB6Joint.Mixed.FourierRows
import MUB6Joint.Mixed.SeedAnchor
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.MixedFourier.SourceTube
open Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175
open QatlibDev.OpenQuestions.MUB6
open QatlibOpenQuestions.MUB6.FourierSeedReuse (Witness)

/-- Exact original SC175 root checks used by the geometric cover at the published radii. -/
abbrev RootChecks : Prop :=
  ∀ c₁ ∈ L1, ∀ c₂ ∈ L2,
    ∃ hs, subL cfg t2cfg (leafLH labs2 labT2 408) c₁ c₂ L3 L4 L5 hs = true

private theorem affine_from_roots (roots : RootChecks) (i : Fin 4) :
    (Pilot.chart i).AffineExclusion := by
  unfold SourceRow.AffineExclusion
  simpa only [Pilot.entry_at] using four_exclude_of_roots roots i

/-- At its published phase frame, a matched chart carries its actual SC175 local exclusion. -/
noncomputable def row_from_roots (roots : RootChecks) (i : Fin 4)
    (c1 : Pilot.MatchedChart i) : Mixed.SeedBallCert :=
  (Pilot.chart i).ofAffine (affine_from_roots roots i) c1

/-- The global family consumes the four genuine SC175 certificates at their published indices. -/
noncomputable def rows_from_roots (roots : RootChecks) (c1 : ∀ i, Pilot.MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert) :
    Fin 2775 → Mixed.SeedBallCert :=
  atlasRows published_id (fun i => row_from_roots roots i (c1 i)) other

/-- The four original chart positions recover the precise SC175 rows. -/
theorem at_original (roots : RootChecks) (c1 : ∀ i, Pilot.MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert) (i : Fin 4) :
    rows_from_roots roots c1 other (published_id i) = row_from_roots roots i (c1 i) :=
  atlasRows_hit published_id published_inj _ other i

/-- Assemble the full orthonormal-basis statement using the same SC175 certificates
at the four original Group00 positions. -/
theorem greatest_from_roots (roots : RootChecks) (c1 : ∀ i, Pilot.MatchedChart i)
    (other : (j : Fin 2775) → j ∉ Set.range published_id → SeedBallCert)
    (edge : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (rows_from_roots roots c1 other) Mixed.noRecords edge j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (rows_from_roots roots c1 other) Mixed.noRecords edge e))
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  have radius : 0 ≤ (rows_from_roots roots c1 other (published_id 0)).r := by
    rw [at_original]
    change 0 ≤ ((Pilot.chart 0).entry.2.val.radius : ℝ)
    have checked := (Pilot.chart 0).entry.2.property
    simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact_mod_cast checked.2.1
  exact Mixed.greatest_from_seed (rows_from_roots roots c1 other) edge hs he
    (published_id 0) radius tao

#print axioms at_original
#print axioms greatest_from_roots
run_cmd do
  for decl in #[``at_original, ``greatest_from_roots] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
