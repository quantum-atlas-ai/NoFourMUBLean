import MUB6Joint.Mixed.Greatest
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace NoFourMUBs.SeedAtlas.Mixed
open Set Hadamard6 NoFourMUBs.Step2 NoFourMUBs.Step2Topology
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibDev.OpenQuestions.MUB6

/-- A clopen set containing one positive matched class also contains the Fourier class. -/
theorem fourier_of_matched (W : Set HadamardClass6) (cl : IsClopen W)
    (s : StrictSeed) (H : Had6) (hm : Matched s H) (inside : hadamardQuotient H ∈ W) :
    fourierClass ∈ W := by
  let f := matchedClassMap L1.matchedExistence
  have all : f ⁻¹' W = univ := by
    apply (cl.preimage (continuous_matchedClassMap L1.matchedExistence matchedUniqueness)).eq_univ
    refine ⟨s, ?_⟩
    change matchedClassMap L1.matchedExistence s ∈ W
    rwa [← matchedClassMap_eq L1.matchedExistence matchedUniqueness s H hm]
  by_contra outside
  obtain ⟨s', H', hm', out'⟩ := exists_matched_mem Wᶜ cl.isClosed.isOpen_compl outside
  apply out'
  rw [matchedClassMap_eq L1.matchedExistence matchedUniqueness s' H' hm']
  exact (show s' ∈ f ⁻¹' W by rw [all]; trivial)

/-- A covered matched representative of either orientation anchors the same clopen atlas at Fourier. -/
private theorem anchor_of_oriented {Ball : Mat6 → Prop} (cl : RecordClopen Ball)
    {p : Seed} {o : ℤˣ} (hp : 0 < seedR p) (H : Had6) (hm : MatchedO o p H.1)
    (inside : CoveredMatrix Ball H.1) : FourierAnchorCertificate Ball := by
  change fourierClass ∈ CoveredClasses Ball
  rcases Int.units_eq_one_or o with rfl | rfl
  · have hp' : 0 < seedR (L1.conjSeed p) := by rw [L1.seedR_conj]; exact hp
    exact fourier_of_matched _ cl ⟨L1.conjSeed p, hp'⟩ (conjugateHadamard H)
      ((matchedO_neg_iff hp' (conjugateHadamard H)).1 (conj_matchedO hm))
      (coveredMatrix_conjugate inside)
  · exact fourier_of_matched _ cl ⟨p, hp⟩ H ((matchedO_neg_iff hp H).1 hm) inside

/-- A single seed containing its zero parameter supplies the Fourier anchor for the entire covered union. -/
theorem anchor_of_seed {σ ι : Type} (S : σ → SeedBallCert)
    (E : ι → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert) (cl : RecordClopen (EdgeAtlasBall S noRecords E))
    (j : σ) (radius : 0 ≤ (S j).r) : FourierAnchorCertificate (EdgeAtlasBall S noRecords E) := by
  have domain : wnorm (0 : Fin 4 → ℝ) ≤ (S j).r := by simpa [wnorm] using radius
  obtain ⟨hp, Q, N, rep, _⟩ := (S j).hC1 0 domain
  obtain ⟨K, hK, hm, _⟩ := rep
  have inSeed : (S j).Ball K := ⟨hK, 0, domain, hm⟩
  exact anchor_of_oriented cl hp ⟨K, hK⟩ hm
    ⟨K, K, Or.inl rfl, Or.inl ⟨j, inSeed⟩, equivalent_refl K⟩

/-- The complete-basis maximum follows from the covered atlas using one real seed with nonnegative radius
to anchor its clopen union. -/
theorem greatest_from_seed (S : Fin 2775 → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE S noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover S noRecords E e))
    (j : Fin 2775) (radius : 0 ≤ (S j).r)
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  have cl := recordFree_clopen S E hs he
  have covered := coverage_of_matched_density _ L1.matchedExistence matchedUniqueness
    (PRM.densityReach PRM.strictCornerCoverage) cl (anchor_of_seed S E cl j radius)
  have upper : ¬ FourMUBs := no_four_mubs (Ball := EdgeAtlasBall S noRecords E)
    ⟨tao, covered, edgeAtlas_excluded S noRecords E⟩
  apply greatest_complete_iff_no_atlas_quartet.mpr
  intro four
  exact upper (NoFourMUBs.OQ.fourMUBs_iff_fourMatrixBases.mpr four)

#print axioms greatest_from_seed
run_cmd do
  for decl in #[``fourier_of_matched, ``anchor_of_seed, ``greatest_from_seed] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end NoFourMUBs.SeedAtlas.Mixed
