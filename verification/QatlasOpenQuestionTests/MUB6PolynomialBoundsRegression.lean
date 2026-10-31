import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6PolynomialBounds
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box

namespace Tests.MUB6PolynomialBoundsRegression
open QuantumAlgorithm QuantumAlgorithm.MUB6Root
open scoped Matrix

def ones : QSource := fun _ _ => (1,0)
def small : Box (Fin 5) := ⟨fun _ => -1/100,fun _ => 1/100⟩
def witness : Witness 5 := polynomialWitness ones 0 1 small
example : polynomialBoundsCheck ones 0 small witness=true := by decide +kernel
example : polynomialBoundsCheck ones (-1) small witness=false := by decide +kernel
example : polynomialBoundsCheck ones 0 small {witness with fr := fun _ => 0}=false := by decide +kernel
example : polynomialBoundsCheck ones 0 (⟨fun _ => 8,fun _ => 9⟩ : Box (Fin 5)) witness=false := by decide +kernel
example : valid small witness := by decide +kernel

def noTargets : Fin 0 → Box (Fin 5) := Fin.elim0
def certificate : CoverTree 5 0 := .contract witness .empty
set_option maxRecDepth 16384 in
example : coverCheck noTargets (polynomialBoundsCheck ones 0) small certificate=true := by decide +kernel

theorem ones_norm (i j : Fin 6) : ‖sourceCast ones i j‖ ≤ 1 := by
  have h : sourceCast ones i j=(1 : ℂ) := by
    apply Complex.ext <;> simp [sourceCast,ones,MUB6Phase.Exact.cast]
  rw [h]; norm_num

/-- A complete finite exclusion of an actual nonlinear phase system, without a Bounds premise. -/
theorem no_ones_phase_solution (θ : Vec 5) (hθ : small.Contains θ)
    (hs : MUB6Phase.Exact.PhaseSolution (sourceCast ones) θ) : False := by
  have hb := polynomialBoundsCheck_sound (sourceCast ones) ones 0 ones_norm
    (fun _ _ => by simp)
  obtain ⟨a,_⟩ := coverCheck_sound (residual (sourceCast ones)) (jacobian (sourceCast ones))
    (residual_along_derivative (sourceCast ones)) noTargets (polynomialBoundsCheck ones 0) hb
    certificate small (by decide +kernel) θ hθ (phaseSolution_zero _ _ hs)
  exact Fin.elim0 a

example (H : QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.MatrixSix) (A : QSource) (eta : ℚ)
    (hH : ∀ i j, ‖H i j‖ ≤ 1) (hA : ∀ i j, ‖H i j-sourceCast A i j‖ ≤ (eta : ℝ))
    (c : CoverTree 5 48) (hc : coverCheck phaseTarget (polynomialBoundsCheck A eta) phaseRoot c=true)
    (B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (h0 : ∀ j, B 0 j=QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j)
    (h1 : ∀ j, B 1 j=fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) : ¬ QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B :=
  no_four_of_polynomial_cover H A eta hH hA c hc B h0 h1
#print axioms QuantumAlgorithm.MUB6Root.polynomialBoundsCheck_sound
#print axioms QuantumAlgorithm.MUB6Root.no_four_of_polynomial_cover
#print axioms Tests.MUB6PolynomialBoundsRegression.no_ones_phase_solution
end Tests.MUB6PolynomialBoundsRegression
