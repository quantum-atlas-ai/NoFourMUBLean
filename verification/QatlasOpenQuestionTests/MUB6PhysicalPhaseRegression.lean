import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6PhysicalPhaseCover
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MutuallyUnbiased
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.UnbiasedBases.ThreeBasis
open Qatlib.Foundations.PureStateMath
open QatlibDev.OpenQuestions.Mub6BallCover.ExclusionCheck
open QatlibDev.OpenQuestions.Mub6Maximum.ThreeBasis

namespace Tests.MUB6PhysicalPhaseRegression
open Qatlib.MUB6Phase Qatlib.MUB6Phase.Exact

example (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 6)) (hψ : ∀ i, Complex.normSq (ψ i) = (1 : ℝ)/6) :
    ∃ θ : Fin 5 → ℝ, ∃ c : ℂ,
      (∀ j, -Real.pi ≤ θ j ∧ θ j ≤ Real.pi) ∧ Complex.normSq c = 1 ∧
      ψ = fun i => c * unitVector θ i := flat_vector_phase_representation ψ hψ

example (H : MatrixSix)
    (cover : ∀ θ : Fin 5 → ℝ, (∀ j, -Real.pi ≤ θ j ∧ θ j ≤ Real.pi) →
      PhaseSolution H θ → ∃ a : Fin 48, InLargeDomain a θ)
    (B : Fin 4 → Fin 6 → Qatlib.Foundations.PureStateMath.QState (Fin 6))
    (h0 : ∀ j, B 0 j = Qatlib.Foundations.PureStateMath.Ket j)
    (h1 : ∀ j, B 1 j = fun i => normalizeHadamard H i j) : ¬ IsFamily B :=
  no_four_with_source_of_phase_cover H cover B h0 h1

example : phase Real.pi = phase (-Real.pi) := by
  unfold phase
  rw [Complex.ofReal_neg,mul_neg,Complex.exp_neg]
  have he : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  rw [he]
  norm_num

#print axioms Qatlib.MUB6Phase.Exact.flat_vector_phase_representation
#print axioms Qatlib.MUB6Phase.Exact.common_candidate_phase_solution
#print axioms Qatlib.MUB6Phase.Exact.no_four_with_source_of_phase_cover
end Tests.MUB6PhysicalPhaseRegression
