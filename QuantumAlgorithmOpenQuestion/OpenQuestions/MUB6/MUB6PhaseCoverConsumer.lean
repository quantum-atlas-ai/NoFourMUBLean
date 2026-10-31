import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6RootCover
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6PhaseJacobian
import Mathlib.Analysis.Real.Pi.Bounds
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge
open QuantumAlgorithm.OpenQuestions.OrderedSearch.TiSdpBridge.Box
open QuantumAlgorithm.Papers.MUBCompletion26.Completion.MUB6DirectCenters

namespace QuantumAlgorithm.MUB6Root
open MUB6Phase.Exact

def phaseRootRadius : ℚ := 55267482437723 / 17592186044416
def phaseRoot : Box (Fin 5) := ⟨fun _ => -phaseRootRadius,fun _ => phaseRootRadius⟩
theorem pi_lt_phaseRootRadius : Real.pi < (phaseRootRadius : ℝ) :=
  Real.pi_lt_d20.trans (by norm_num [phaseRootRadius])
def phaseTarget (a : Fin 48) : Box (Fin 5) :=
  ⟨fun j => center a j-largeRadius,fun j => center a j+largeRadius⟩

theorem phaseRoot_contains (θ : Vec 5) (hθ : ∀ j, -Real.pi ≤ θ j ∧ θ j ≤ Real.pi) :
    phaseRoot.Contains θ := by
  intro j
  have hp := pi_lt_phaseRootRadius
  have hh := hθ j
  simp only [phaseRoot,Rat.cast_neg]
  constructor <;> linarith

theorem phaseTarget_domain (a : Fin 48) (θ : Vec 5) (h : (phaseTarget a).Contains θ) :
    InLargeDomain a θ := by
  intro j
  have hh := h j
  dsimp [phaseTarget] at hh
  push_cast at hh
  rw [abs_le]
  constructor <;> linarith [hh.1,hh.2]

/-- Full acceptance, not an assertion of coverage, now supplies the physical premise. -/
theorem no_four_of_checked_phase_cover (H : QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.MatrixSix)
    (boundsCheck : Box (Fin 5) → Witness 5 → Bool)
    (hsound : ∀ b w, boundsCheck b w=true → Bounds (residual H) (jacobian H) b w)
    (c : CoverTree 5 48) (hcheck : coverCheck phaseTarget boundsCheck phaseRoot c=true)
    (B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (h0 : ∀ j, B 0 j=QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j)
    (h1 : ∀ j, B 1 j=fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) : ¬ QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B := by
  apply no_four_with_source_of_phase_cover H ?_ B h0 h1
  intro θ hθ hs
  obtain ⟨a,ha⟩ := coverCheck_sound (residual H) (jacobian H)
    (residual_along_derivative H) phaseTarget boundsCheck hsound c phaseRoot hcheck
    θ (phaseRoot_contains θ hθ) (phaseSolution_zero H θ hs)
  exact ⟨a,phaseTarget_domain a θ ha⟩
end QuantumAlgorithm.MUB6Root
