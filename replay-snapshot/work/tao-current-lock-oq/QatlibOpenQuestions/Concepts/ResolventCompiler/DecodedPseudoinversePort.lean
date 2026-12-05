import QatlibOpenQuestions.Concepts.ResolventCompiler.RectangularReciprocalError
import QatlibOpenQuestions.Concepts.ResolventCompiler.ReciprocalMatrixPolynomial
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.CoherentSim.CoherentOAA.BlockRobustness
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SignalPrimitive.HermitianQSVT
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

/-! OQ source-PR candidate. Decode the rectangular inverse port at the
actual coefficient mass. The complete PREP error is multiplied by that
mass, and the output/input dilation selectors have the inverse direction. -/
set_option autoImplicit false
namespace Qatlib.DecodedPseudoinversePortCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Polynomial
open ReciprocalChebyshevDataCandidate ReciprocalMatrixPolynomialCandidate RectangularReciprocalErrorCandidate

variable {H I O : Type} [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
open scoped Matrix.Norms.L2Operator

theorem decoded_pseudoinverse_port (A : Matrix O I ℂ) (κ p : ℕ) (hκ : 2 ≤ κ)
    (hgap : ∀ i : Fin (Fintype.card I), 0 < matrixSingularValues A i →
      matrixSingularValues A i ∈ Set.Icc (κ : ℝ)⁻¹ 1)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (R : Matrix H (O ⊕ I) ℂ) (hR : IsIsometry R) (δ : ℝ) (hδ : 0 ≤ δ)
    (herr : ‖compress R U R-
      (mass (cutoffB κ p) (cutoffJ κ p) : ℝ)⁻¹ •
        aeval (hermitianDilation A) (polynomial (cutoffB κ p) (cutoffJ κ p))‖ ≤ δ) :
    BlockEncoding (matrixPseudoinverse A) U (R*dilationRightᴴ) (R*dilationLeftᴴ)
      (mass (cutoffB κ p) (cutoffJ κ p) : ℝ)
      (((2 : ℝ)^p)⁻¹+(mass (cutoffB κ p) (cutoffJ κ p) : ℝ)*δ) := by
  let S : ℝ := mass (cutoffB κ p) (cutoffJ κ p)
  let P := aeval (hermitianDilation A) (polynomial (cutoffB κ p) (cutoffJ κ p))
  let C := compress (R*dilationRightᴴ) U (R*dilationLeftᴴ)
  let T := compress dilationRightᴴ P dilationLeftᴴ
  have hS : 0 < S := by
    dsimp [S]
    exact_mod_cast mass_pos (cutoffB κ p) (cutoffJ κ p) (cutoff_basics κ p hκ).2.1
  have hl := dilationRight_adjoint_isIsometry (I := I) (O := O)
  have hr := dilationLeft_adjoint_isIsometry (I := I) (O := O)
  have hc : C=compress dilationRightᴴ (compress R U R) dilationLeftᴴ := by
    simp only [C,compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hs : compress dilationRightᴴ (S⁻¹ • P) dilationLeftᴴ=S⁻¹ • T := by
    simp only [T,compress,Matrix.mul_smul,Matrix.smul_mul]
  have he : ‖C-S⁻¹ • T‖ ≤ δ := by
    rw [hc,← hs]
    exact (compress_sub_norm_le hl hr _ _).trans herr
  have hscaled : ‖S • C-T‖ ≤ S*δ := by
    have hid : S • C-T=S • (C-S⁻¹ • T) := by
      rw [smul_sub,smul_smul,mul_inv_cancel₀ hS.ne',one_smul]
    rw [hid,norm_smul,Real.norm_of_nonneg hS.le]
    exact mul_le_mul_of_nonneg_left he hS.le
  have hp : ‖T-matrixPseudoinverse A‖ ≤ ((2 : ℝ)^p)⁻¹ :=
    pseudoinverse_block_error A κ p hκ hgap
  refine ⟨hU,Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hR hl,Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hR hr,hS,by positivity,?_⟩
  change ‖matrixPseudoinverse A-S • C‖ ≤ ((2 : ℝ)^p)⁻¹+S*δ
  calc
    _ = ‖(matrixPseudoinverse A-T)+(T-S • C)‖ := by congr 1; abel
    _ ≤ ‖matrixPseudoinverse A-T‖+‖T-S • C‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (by simpa only [norm_sub_rev] using hp) (by simpa only [norm_sub_rev] using hscaled)

#print axioms decoded_pseudoinverse_port
end Qatlib.DecodedPseudoinversePortCandidate
