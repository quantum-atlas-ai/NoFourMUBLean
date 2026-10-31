import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6DirectDomainEndpoint
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis
open QuantumAlgorithm.Papers.MUBCompletion26.Completion
open QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate
open QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6DirectCenters

namespace Tests.MUB6DirectDomainRegression
open QuantumAlgorithm QuantumAlgorithm.MUB6Phase QuantumAlgorithm.MUB6Phase.Exact


example (a : Fin 48) : RowPass a := all_rows a
example (a : Fin 48) : PairPass a a :=
  ((all_rows a) a (le_refl a)).resolve_left (fun h => QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.graph.loopless.irrefl a h)

example (a : Fin 48) : InDomain a (fun j => (center a j : ℝ)) := by
  intro j
  simp only [sub_self,abs_zero]
  norm_num [smallRadius,QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6DirectCenters.grid]

example (a : Fin 48) (α β : Fin 5 → ℝ)
    (hα : InLargeDomain a α) (hβ : InLargeDomain a β) :
    (1 : ℝ)/300 < ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (unitVector α) (unitVector β)‖ :=
  large_domain_unit_gap a a (fun h => QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.graph.loopless.irrefl a h) α β hα hβ

example (label : Fin 6 → Fin 48) (θ : Fin 6 → Fin 5 → ℝ) (c : Fin 6 → ℂ)
    (hθ : ∀ j, InLargeDomain (label j) (θ j)) (hc : ∀ j, Complex.normSq (c j) = 1) :
    (1 : ℝ)/7500 < gramDefectSquared (domainColumns θ c) :=
  large_domains_gram_gap label θ c hθ hc

example (label : Fin 6 → Fin 48) (θ : Fin 6 → Fin 5 → ℝ) (c : Fin 6 → ℂ)
    (hθ : ∀ j, InDomain (label j) (θ j)) (hc : ∀ j, Complex.normSq (c j) = 1) :
    (1 : ℝ)/1200 < gramDefectSquared (domainColumns θ c) :=
  small_domains_gram_gap label θ c hθ hc

example (label : Fin 3 → Fin 48) (θ : Fin 3 → Fin 5 → ℝ) (c : Fin 3 → ℂ)
    (hθ : ∀ j, InLargeDomain (label j) (θ j)) (hc : ∀ j, Complex.normSq (c j) = 1)
    (ho : ∀ i j : Fin 3, i ≠ j → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (domainColumns θ c i) (domainColumns θ c j) = 0) : False :=
  no_three_in_large_domains label θ c hθ hc ho

example (candidate : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6) → Prop)
    (cover : ∀ ψ, candidate ψ → ∃ a : Fin 48, ∃ θ : Fin 5 → ℝ, ∃ c : ℂ,
      InLargeDomain a θ ∧ Complex.normSq c = 1 ∧ ψ = fun i => c * unitVector θ i)
    (B : Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (hB : ∀ j, candidate (B j)) :
    ¬ QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.OrthonormalColumns B := no_basis_of_large_domain_cover candidate cover B hB

example (a : Fin 48) :
    InLargeDomain a (fun j => (center a j : ℝ)+(largeRadius : ℝ)) := by
  intro j
  simp only [add_sub_cancel_left]
  exact le_of_eq (abs_of_nonneg (by norm_num [largeRadius,QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6DirectCenters.grid]))

#print axioms QuantumAlgorithm.MUB6Phase.Exact.all_rows
#print axioms QuantumAlgorithm.MUB6Phase.Exact.checked_unit_gap
#print axioms QuantumAlgorithm.MUB6Phase.Exact.small_domains_gram_gap
#print axioms QuantumAlgorithm.MUB6Phase.Exact.large_domains_gram_gap
#print axioms QuantumAlgorithm.MUB6Phase.Exact.no_three_in_large_domains
#print axioms QuantumAlgorithm.MUB6Phase.Exact.no_basis_of_large_domain_cover
end Tests.MUB6DirectDomainRegression
