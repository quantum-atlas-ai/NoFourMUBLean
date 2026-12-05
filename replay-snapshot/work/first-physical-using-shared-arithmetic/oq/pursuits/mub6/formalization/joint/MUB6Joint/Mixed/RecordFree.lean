import NoFourMUBs.OQ.Model
import NoFourMUBs.Final
import MUB6Joint.Mixed.EdgeXAtlas
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
The published numerical atlas stores seed and edge balls, an empty list of full
records, and a separate Tao test. This assembly accepts that layout.
-/

set_option autoImplicit false
set_option warningAsError true

open Hadamard6 Set NoFourMUBs.Step2 NoFourMUBs.Step2Topology
open NoFourMUBs.OQ

noncomputable section

namespace NoFourMUBs.SeedAtlas.Mixed
open NoFourMUBs.SeedAtlas.Mixed.EdgeX

/-- The family corresponding to the empty full-record array. -/
def noRecords : Empty → RecordCert := Empty.elim

/-- Even for one primitive cube root, a Tao representative cannot belong to an empty record atlas. -/
theorem noRecords_cannot_supply_tao_field :
    ¬ (∀ ω, IsPrimitiveCubicPhase ω →
      ∃ K, InAtlas noRecords K ∧ Equivalent (taoMatrix ω) K) := by
  intro h
  obtain ⟨K, hK, _⟩ := h standardOmega standardOmega_isPrimitiveCubicPhase
  obtain ⟨i, _⟩ := hK
  exact i.elim

section Atlas

variable {σ ι : Type} [Finite σ] [Finite ι]
variable (S : σ → SeedBallCert) (E : ι → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)

/-- The compact seed/edge union is relatively open by the concrete boundary transfers. -/
theorem recordFree_clopen
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE S noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover S noRecords E e)) :
    RecordClopen (EdgeAtlasBall S noRecords E) := by
  have hpre : hadamardQuotient ⁻¹' CoveredClasses (EdgeAtlasBall S noRecords E) =
      {M : Had6 | CoveredMatrix (EdgeAtlasBall S noRecords E) M.1} := rfl
  constructor
  · rw [← isQuotientMap_hadamardQuotient.isClosed_preimage, hpre]
    exact isClosed_covered_of_compact _ (isCompact_edgeAtlasBall S noRecords E)
  · rw [← isQuotientMap_hadamardQuotient.isOpen_preimage, hpre]
    convert isOpen_interiorTargetE S noRecords E using 1
    ext M
    exact covered_iff_interiorTargetE S noRecords E hs (fun i => i.elim) he M.2

omit [Finite σ] [Finite ι] in
/-- A certified Fourier point on an edge ball also belongs to the seed/edge union. -/
theorem recordFree_fourierAnchor
    (hf : ∃ e, CoveredMatrix (E e).Ball fourierHadamard.1) :
    FourierAnchorCertificate (EdgeAtlasBall S noRecords E) := by
  obtain ⟨e, G, K, hG, hK, hGK⟩ := hf
  exact ⟨G, K, hG, Or.inr (Or.inr ⟨e, hK⟩), hGK⟩

/-- The anchor and certified seed/edge boundary transfers cover all non-Tao classes. -/
theorem recordFree_nonTaoCovered
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE S noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover S noRecords E e))
    (hf : ∃ e, CoveredMatrix (E e).Ball fourierHadamard.1) :
    ∀ H, Hadamard6.IsHadamard H → ¬ IsTaoOrbit H →
      CoveredMatrix (EdgeAtlasBall S noRecords E) H :=
  Step2.coverage_of_matched_density _ L1.matchedExistence Step2.matchedUniqueness
    (PRM.densityReach PRM.strictCornerCoverage)
    (recordFree_clopen S E hs he) (recordFree_fourierAnchor S E hf)

/-- A separate Tao exclusion and the semantic seed/edge certificates exclude four arbitrary bases. -/
theorem noFourMatrixBases_of_recordFreeAtlas
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE S noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover S noRecords E e))
    (hf : ∃ e, CoveredMatrix (E e).Ball fourierHadamard.1)
    (htao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    ¬ FourMatrixBases := by
  have upper : ¬ FourMUBs := no_four_mubs (Ball := EdgeAtlasBall S noRecords E)
    ⟨htao, recordFree_nonTaoCovered S E hs he hf, edgeAtlas_excluded S noRecords E⟩
  exact fun f => upper (fourMUBs_iff_fourMatrixBases.mpr f)

end Atlas

/-- The published file has exactly 2775 seed entries, no full records and one edge. -/
example (S : Fin 2775 → SeedBallCert) (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE S noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover S noRecords E e))
    (hf : CoveredMatrix (E 0).Ball fourierHadamard.1)
    (htao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    ¬ FourMatrixBases :=
  noFourMatrixBases_of_recordFreeAtlas S E hs he ⟨0, hf⟩ htao

#print axioms noRecords_cannot_supply_tao_field
#print axioms noFourMatrixBases_of_recordFreeAtlas

open Lean in
run_cmd do
  for target in #[``noRecords_cannot_supply_tao_field, ``noFourMatrixBases_of_recordFreeAtlas] do
    for axiomName in ← collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"

end NoFourMUBs.SeedAtlas.Mixed
