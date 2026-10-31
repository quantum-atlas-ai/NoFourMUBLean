import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6DirectSemantics
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck
open QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate

namespace Tests.MUB6DirectEvaluationRegression
open QuantumAlgorithm QuantumAlgorithm.MUB6Phase QuantumAlgorithm.MUB6Phase.Exact

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
example : ∀ b : Fin 48, QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6A119Certificate.Edge 0 b ∨ PairPass 0 b := by decide +kernel

example : PairPass 0 0 := by decide +kernel
example : ¬ PairPass 0 23 := by decide +kernel
example (x : ℚ) : cast (qPolynomial x) = polynomial32 (x : ℝ) := cast_polynomial x
example (a b : Fin 48) (hp : PairPass a b) (α β : Fin 5 → ℝ)
    (hα : InDomain a α) (hβ : InDomain b β) :
    (1 : ℝ)/120 < ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (unitVector α) (unitVector β)‖ :=
  checked_unit_gap a b hp α β hα hβ
example (θ : Fin 5 → ℝ) : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Normalized (unitVector θ) := unitVector_normalized θ

#print axioms QuantumAlgorithm.MUB6Phase.Exact.cast_polynomial
#print axioms QuantumAlgorithm.MUB6Phase.Exact.checked_raw_gap
#print axioms QuantumAlgorithm.MUB6Phase.Exact.checked_unit_gap
end Tests.MUB6DirectEvaluationRegression
