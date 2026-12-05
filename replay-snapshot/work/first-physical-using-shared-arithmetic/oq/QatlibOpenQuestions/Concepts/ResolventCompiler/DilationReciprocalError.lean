module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.HermitianInverseApproximation
public import QatlibOpenQuestions.Concepts.ResolventCompiler.ReciprocalIntegerError

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
/-! OQ source-PR candidate. The explicit two-sided inverse produces the
Hermitian spectral gap and the lower-left inverse block with norm error1.
The inverse is proof evidence, not an input to the actual source word. -/
set_option autoImplicit false
namespace Qatlib.DilationReciprocalErrorCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Polynomial
open HermitianInverseApproximationCandidate ReciprocalChebyshevDataCandidate ReciprocalIntegerErrorCandidate

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem dilation_inverse (A B : Matrix I I ℂ) (hAB : A*B=1) (hBA : B*A=1) :
    hermitianDilation Bᴴ*hermitianDilation A=1 ∧ hermitianDilation A*hermitianDilation Bᴴ=1 := by
  have hABa : Bᴴ*Aᴴ=1 := by simpa using congrArg Matrix.conjTranspose hAB
  have hBAa : Aᴴ*Bᴴ=1 := by simpa using congrArg Matrix.conjTranspose hBA
  constructor <;>
    simp [hermitianDilation,Matrix.fromBlocks_multiply,hAB,hBA,hABa,hBAa]

theorem compress_dilation_selectors21 (M : Matrix (I ⊕ I) (I ⊕ I) ℂ) :
    compress dilationRightᴴ M dilationLeftᴴ=M.toBlocks₂₁ := by
  unfold compress
  rw [Matrix.conjTranspose_conjTranspose]
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  simp [dilationLeft,dilationRight,Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows]

theorem dilation_polynomial_error (A B : Matrix I I ℂ) (hAB : A*B=1) (hBA : B*A=1)
    (κ p : ℕ) (hκ : 2 ≤ κ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ κ) :
    ‖aeval (hermitianDilation A) (polynomial (cutoffB κ p) (cutoffJ κ p))-hermitianDilation Bᴴ‖ ≤
      ((2 : ℝ)^p)⁻¹ := by
  have hD : (hermitianDilation A).IsHermitian := hermitianDilation_adjoint A
  have hDn : ‖hermitianDilation A‖ ≤ 1 := by rwa [hermitianDilation_norm]
  have hEn : ‖hermitianDilation Bᴴ‖ ≤ κ := by rwa [hermitianDilation_norm,Matrix.l2_opNorm_conjTranspose]
  exact polynomial_inverse_error _ _ hD (dilation_inverse A B hAB hBA).1 (κ : ℝ)
    (by exact_mod_cast (by omega : 0 < κ)) hDn hEn _ _ (by positivity)
    (fun x hx => (integer_cutoff_error κ p hκ x hx).le)

theorem inverse_block_error (A B : Matrix I I ℂ) (hAB : A*B=1) (hBA : B*A=1)
    (κ p : ℕ) (hκ : 2 ≤ κ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ κ) :
    ‖compress dilationRightᴴ
        (aeval (hermitianDilation A) (polynomial (cutoffB κ p) (cutoffJ κ p))) dilationLeftᴴ-B‖ ≤
      ((2 : ℝ)^p)⁻¹ := by
  have h := (compress_sub_norm_le (dilationRight_adjoint_isIsometry (I := I) (O := I))
    dilationLeft_adjoint_isIsometry
    (aeval (hermitianDilation A) (polynomial (cutoffB κ p) (cutoffJ κ p)))
    (hermitianDilation Bᴴ)).trans (dilation_polynomial_error A B hAB hBA κ p hκ hA hB)
  simpa only [compress_dilation_selectors21,hermitianDilation,Matrix.toBlocks_fromBlocks₂₁,
    Matrix.conjTranspose_conjTranspose] using h

#print axioms dilation_polynomial_error
#print axioms inverse_block_error
end Qatlib.DilationReciprocalErrorCandidate
