import QatlibOpenQuestions.Concepts.ResolventCompiler.CompletedSignalConstruction
import Qatlib.Concepts.MpsAdaptation.MpsTransfer.PositiveComplementSqrt
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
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
/-!
Candidate retained in the OQ source PR for Dev review. This module does not
complete the original CARE chain or supply an elementary-gate compiler.
-/
set_option autoImplicit false
namespace Qatlib.CompletedSignalStabilityCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem square_cap (A : Matrix I I ℂ) (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 5/8) :
    (A*A).PosSemidef ∧ ((25/64 : ℝ) • (1 : Matrix I I ℂ)-A*A).PosSemidef := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hstar : Aᴴ=A := hA
  have hp : (A*A).PosSemidef := by
    simpa only [hstar] using Matrix.posSemidef_conjTranspose_mul_self A
  have hn : ‖A*A‖ ≤ (25/64 : ℝ) := by
    calc
      _ ≤ ‖A‖*‖A‖ := norm_mul_le _ _
      _ ≤ (5/8 : ℝ)*(5/8) := mul_le_mul hAn hAn (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hle : A*A ≤ (25/64 : ℝ) • (1 : Matrix I I ℂ) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (CStarAlgebra.norm_le_iff_le_algebraMap (A*A) (by norm_num : (0 : ℝ) ≤ 25/64) hp.nonneg).mp hn
  exact ⟨hp,(sub_nonneg.mpr hle).posSemidef⟩

theorem square_difference (A B : Matrix I I ℂ) (hA : ‖A‖ ≤ 5/8) (hB : ‖B‖ ≤ 5/8) :
    ‖A*A-B*B‖ ≤ (5/4 : ℝ)*‖A-B‖ := by
  have he : A*A-B*B = A*(A-B)+(A-B)*B := by
    simp only [Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [he]
  calc
    _ ≤ ‖A*(A-B)‖+‖(A-B)*B‖ := norm_add_le _ _
    _ ≤ ‖A‖*‖A-B‖+‖A-B‖*‖B‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (5/8 : ℝ)*‖A-B‖+‖A-B‖*(5/8) := add_le_add
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
    _ = _ := by ring

/-- Noncommuting Hermitian contractions have a nonexpansive complement-root
map in this interior window; no common eigenbasis is assumed or supplied. -/
theorem sqrt_complement_nonexpansive (A B : Matrix I I ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAn : ‖A‖ ≤ 5/8) (hBn : ‖B‖ ≤ 5/8) :
    ‖positiveComplementSqrt (A*A)-positiveComplementSqrt (B*B)‖ ≤ ‖A-B‖ := by
  have hAc := square_cap A hA hAn
  have hBc := square_cap B hB hBn
  have h := positive_complement_sqrt_stability (A*A) (B*B) (25/64)
    (by norm_num) (by norm_num) hAc.1 hAc.2 hBc.1 hBc.2
  have hdpos : 0 < 2*Real.sqrt (1-(25/64 : ℝ)) := by positivity
  have hd : (5/4 : ℝ) ≤ 2*Real.sqrt (1-(25/64 : ℝ)) := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1-25/64)
    nlinarith [Real.sqrt_nonneg (1-(25/64 : ℝ))]
  apply h.trans
  apply (div_le_iff₀ hdpos).mpr
  calc
    _ ≤ (5/4 : ℝ)*‖A-B‖ := square_difference A B hAn hBn
    _ ≤ (2*Real.sqrt (1-(25/64 : ℝ)))*‖A-B‖ :=
      mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ = _ := mul_comm _ _

noncomputable def completed (A : Matrix I I ℂ) : Matrix I I ℂ :=
  positiveComplementSqrt (A*A)+Complex.I • A

theorem completed_lipschitz (A B : Matrix I I ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAn : ‖A‖ ≤ 5/8) (hBn : ‖B‖ ≤ 5/8) :
    ‖completed A-completed B‖ ≤ 2*‖A-B‖ := by
  have he : completed A-completed B =
      (positiveComplementSqrt (A*A)-positiveComplementSqrt (B*B))+Complex.I • (A-B) := by
    simp only [completed,smul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖positiveComplementSqrt (A*A)-positiveComplementSqrt (B*B)‖+‖Complex.I • (A-B)‖ :=
      norm_add_le _ _
    _ ≤ ‖A-B‖+‖Complex.I • (A-B)‖ :=
      add_le_add (sqrt_complement_nonexpansive A B hA hB hAn hBn)
        (le_refl ‖Complex.I • (A-B)‖)
    _ = _ := by simp [norm_smul,Complex.norm_I]; ring

theorem finished_lipschitz (S A B : Matrix I I ℂ) (hS : S ∈ Matrix.unitaryGroup I ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAn : ‖A‖ ≤ 5/8) (hBn : ‖B‖ ≤ 5/8) :
    ‖S*completed A-S*completed B‖ ≤ 2*‖A-B‖ := by
  rw [← Matrix.mul_sub]
  exact (norm_mul_le _ _).trans
    (((mul_le_mul_of_nonneg_right (l2_norm_unitary_le_one hS) (norm_nonneg _)).trans_eq
      (one_mul _)).trans (completed_lipschitz A B hA hB hAn hBn))

theorem initialized_physical_bias {H : Type} [Fintype H] [DecidableEq H]
    (W : Matrix H H ℂ) (F : Matrix H I ℂ) (hF : IsIsometry F)
    (S A B : Matrix I I ℂ) (hS : S ∈ Matrix.unitaryGroup I ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAn : ‖A‖ ≤ 5/8) (hBn : ‖B‖ ≤ 5/8)
    (e : ℝ) (he : ‖W*F-F*(S*completed A)‖ ≤ e) :
    ‖W*F-F*(S*completed B)‖ ≤ e+2*‖A-B‖ := by
  have hid : W*F-F*(S*completed B) =
      (W*F-F*(S*completed A))+F*(S*completed A-S*completed B) := by
    simp only [Matrix.mul_sub]
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply add_le_add he
  exact (Matrix.l2_opNorm_mul _ _).trans
    (((mul_le_mul_of_nonneg_right (isometry_norm_le hF) (norm_nonneg _)).trans_eq
      (one_mul _)).trans (finished_lipschitz S A B hS hA hB hAn hBn))

end Qatlib.CompletedSignalStabilityCandidate
