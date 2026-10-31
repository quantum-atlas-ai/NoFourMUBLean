import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6DirectAllChecks
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6DirectLargeDomains
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis
open QuantumAlgorithm.Papers.MUBCompletion26.Completion
open QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate

namespace QuantumAlgorithm.MUB6Phase.Exact


private theorem inner_norm_comm (x y : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) : ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner x y‖ = ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner y x‖ := by
  have h := QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normSq_inner_comm x y
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner x y),norm_nonneg (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner y x)]

theorem domain_unit_gap (a b : Fin 48) (hno : ¬ QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.Edge a b)
    (α β : Fin 5 → ℝ) (hα : InDomain a α) (hβ : InDomain b β) :
    (1 : ℝ)/120 < ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (unitVector α) (unitVector β)‖ := by
  rcases le_total a b with hab | hba
  · exact checked_unit_gap a b (((all_rows a) b hab).resolve_left hno) α β hα hβ
  · rw [inner_norm_comm]
    exact checked_unit_gap b a (((all_rows b) a hba).resolve_left (fun h => hno (Or.symm h)))
      β α hβ hα

theorem large_domain_unit_gap (a b : Fin 48) (hno : ¬ QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.Edge a b)
    (α β : Fin 5 → ℝ) (hα : InLargeDomain a α) (hβ : InLargeDomain b β) :
    (1 : ℝ)/300 < ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (unitVector α) (unitVector β)‖ := by
  rcases le_total a b with hab | hba
  · exact checked_large_unit_gap a b (((all_rows a) b hab).resolve_left hno) α β hα hβ
  · rw [inner_norm_comm]
    exact checked_large_unit_gap b a (((all_rows b) a hba).resolve_left (fun h => hno (Or.symm h)))
      β α hβ hα

noncomputable def domainColumns {n : ℕ} (θ : Fin n → Fin 5 → ℝ) (c : Fin n → ℂ) :
    Fin n → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6) := fun j i => c j * unitVector (θ j) i

theorem column_overlap_norm {n : ℕ} (θ : Fin n → Fin 5 → ℝ) (c : Fin n → ℂ)
    (hc : ∀ j, Complex.normSq (c j) = 1) (i j : Fin n) :
    ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (domainColumns θ c i) (domainColumns θ c j)‖ =
      ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (unitVector (θ i)) (unitVector (θ j))‖ := by
  have hn (k : Fin n) : ‖c k‖ = 1 := by
    have h := hc k
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (c k)]
  change ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun t => c i * unitVector (θ i) t)
    (fun t => c j * unitVector (θ j) t)‖ = _
  rw [QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.inner_rephase]
  simp only [norm_mul,Complex.norm_conj,hn,one_mul]

/-- All six angles may vary independently, including different points with the same label. -/
theorem small_domains_gram_gap (label : Fin 6 → Fin 48)
    (θ : Fin 6 → Fin 5 → ℝ) (c : Fin 6 → ℂ)
    (hθ : ∀ j, InDomain (label j) (θ j)) (hc : ∀ j, Complex.normSq (c j) = 1) :
    (1 : ℝ)/1200 < gramDefectSquared (domainColumns θ c) := by
  classical
  apply gram_gap_one_over_1200 (domainColumns θ c) (positionGraph QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.graph label)
    (positionGraph_triangleFree QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.graph QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.graph_triangleFree label)
  intro i j _hij hno
  rw [column_overlap_norm θ c hc]
  exact domain_unit_gap (label i) (label j) hno (θ i) (θ j) (hθ i) (hθ j)

/-- Enlarged domains match the covering leaves; uniqueness of roots is not a premise. -/
theorem large_domains_gram_gap (label : Fin 6 → Fin 48)
    (θ : Fin 6 → Fin 5 → ℝ) (c : Fin 6 → ℂ)
    (hθ : ∀ j, InLargeDomain (label j) (θ j)) (hc : ∀ j, Complex.normSq (c j) = 1) :
    (1 : ℝ)/7500 < gramDefectSquared (domainColumns θ c) := by
  classical
  have hs (i j : Fin 6) (_hij : i ≠ j)
      (hno : ¬ (positionGraph QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.graph label).Adj i j) :
      (1 : ℝ)/90000 < Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (domainColumns θ c i) (domainColumns θ c j)) := by
    have h := large_domain_unit_gap (label i) (label j) hno (θ i) (θ j) (hθ i) (hθ j)
    rw [Complex.normSq_eq_norm_sq,column_overlap_norm θ c hc]
    nlinarith [norm_nonneg (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (unitVector (θ i)) (unitVector (θ j)))]
  have h := gram_gap_of_triangleFree (domainColumns θ c)
    (positionGraph QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.graph label)
    (positionGraph_triangleFree QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.graph QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.graph_triangleFree label)
    ((1 : ℝ)/90000) (by norm_num) hs
  norm_num at h ⊢
  exact h

theorem no_basis_in_large_domains (label : Fin 6 → Fin 48)
    (θ : Fin 6 → Fin 5 → ℝ) (c : Fin 6 → ℂ)
    (hθ : ∀ j, InLargeDomain (label j) (θ j)) (hc : ∀ j, Complex.normSq (c j) = 1) :
    ¬ QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.OrthonormalColumns (domainColumns θ c) := by
  intro h
  have hg := large_domains_gram_gap label θ c hθ hc
  rw [gramDefectSquared_eq_zero _ h] at hg
  norm_num at hg

/-- The whole union of large domains contains no three mutually orthogonal states. -/
theorem no_three_in_large_domains (label : Fin 3 → Fin 48)
    (θ : Fin 3 → Fin 5 → ℝ) (c : Fin 3 → ℂ)
    (hθ : ∀ j, InLargeDomain (label j) (θ j)) (hc : ∀ j, Complex.normSq (c j) = 1)
    (ho : ∀ i j : Fin 3, i ≠ j → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (domainColumns θ c i) (domainColumns θ c j) = 0) :
    False := by
  have hadj (i j : Fin 3) (hij : i ≠ j) : QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.Edge (label i) (label j) := by
    by_contra hno
    have h := large_domain_unit_gap (label i) (label j) hno (θ i) (θ j) (hθ i) (hθ j)
    rw [← column_overlap_norm θ c hc i j,ho i j hij] at h
    norm_num at h
  exact QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.graph_triangleFree _ (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨hadj 0 1 (by decide),hadj 0 2 (by decide),hadj 1 2 (by decide)⟩)

/-- The only missing input here is candidate COVERAGE by the actual angle domains. -/
theorem no_basis_of_large_domain_cover (candidate : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6) → Prop)
    (cover : ∀ ψ, candidate ψ → ∃ a : Fin 48, ∃ θ : Fin 5 → ℝ, ∃ c : ℂ,
      InLargeDomain a θ ∧ Complex.normSq c = 1 ∧ ψ = fun i => c * unitVector θ i)
    (B : Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (hB : ∀ j, candidate (B j)) :
    ¬ QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.OrthonormalColumns B := by
  classical
  choose label θ c hθ hc he using fun j => cover (B j) (hB j)
  have hEq : B = domainColumns θ c := by funext j; exact he j
  rw [hEq]
  exact no_basis_in_large_domains label θ c hθ hc

end QuantumAlgorithm.MUB6Phase.Exact
