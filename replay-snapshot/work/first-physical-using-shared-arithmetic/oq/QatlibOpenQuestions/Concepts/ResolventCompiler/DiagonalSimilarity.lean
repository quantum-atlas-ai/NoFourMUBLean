import QatlibOpenQuestions.Concepts.ResolventCompiler.SeparatedScalarCertificate
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. A two-sided similarity carries diagonal
algebra and scalar norm bounds into the original finite matrix space.
Similarity data are proof evidence, not runtime basis access. -/
set_option autoImplicit false
namespace Qatlib.DiagonalSimilarityCandidate
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def lift (V W : Matrix I I ℂ) (d : I → ℂ) : Matrix I I ℂ := V*Matrix.diagonal d*W

theorem lift_one (V W : Matrix I I ℂ) (hVW : V*W=1) : lift V W (fun _ => 1)=1 := by
  simpa only [lift,Matrix.diagonal_one,Matrix.mul_one] using! hVW

theorem lift_mul (V W : Matrix I I ℂ) (hWV : W*V=1) (d e : I → ℂ) :
    lift V W d*lift V W e=lift V W (fun i => d i*e i) := by
  calc
    _ = V*(Matrix.diagonal d*(W*V)*Matrix.diagonal e)*W := by simp only [lift,Matrix.mul_assoc]
    _ = _ := by rw [hWV,Matrix.mul_one,Matrix.diagonal_mul_diagonal]; rfl

theorem lift_sub (V W : Matrix I I ℂ) (d e : I → ℂ) :
    lift V W d-lift V W e=lift V W (fun i => d i-e i) := by
  have hd : Matrix.diagonal (fun i => d i-e i)=Matrix.diagonal d-Matrix.diagonal e := by
    ext i j
    by_cases hij : i=j <;> simp [hij]
  simp only [lift,hd,Matrix.mul_sub,Matrix.sub_mul]

theorem lift_smul (V W : Matrix I I ℂ) (z : ℂ) (d : I → ℂ) :
    z • lift V W d=lift V W (fun i => z*d i) := by
  have hd : Matrix.diagonal (fun i => z*d i)=z • Matrix.diagonal d := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.smul_apply,hij]
  simp only [lift,hd,Matrix.mul_smul,Matrix.smul_mul]

theorem lift_pow (V W : Matrix I I ℂ) (hVW : V*W=1) (hWV : W*V=1) (d : I → ℂ) (n : ℕ) :
    (lift V W d)^n=lift V W (fun i => (d i)^n) := by
  induction n with
  | zero => simp [lift_one V W hVW]
  | succ n ih =>
    rw [pow_succ,ih,lift_mul V W hWV]
    simp only [pow_succ]

theorem lift_inverse_pair (V W : Matrix I I ℂ) (hVW : V*W=1) (hWV : W*V=1)
    (d : I → ℂ) (hd : ∀ i, d i≠0) :
    lift V W d*lift V W (fun i => (d i)⁻¹)=1 ∧
      lift V W (fun i => (d i)⁻¹)*lift V W d=1 := by
  constructor
  · rw [lift_mul V W hWV]
    simpa only [mul_inv_cancel₀ (hd _)] using! lift_one V W hVW
  · rw [lift_mul V W hWV]
    simpa only [inv_mul_cancel₀ (hd _)] using! lift_one V W hVW

theorem lift_norm (V W : Matrix I I ℂ) (hκ : ‖V‖*‖W‖ ≤ 6)
    (d : I → ℂ) (r : ℝ) (hr : 0 ≤ r) (hd : ∀ i, ‖d i‖ ≤ r) : ‖lift V W d‖ ≤ 6*r := by
  have hD : ‖Matrix.diagonal d‖ ≤ r := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hr).2 hd
  calc
    _ ≤ ‖V‖*‖Matrix.diagonal d‖*‖W‖ := norm_mul₃_le
    _ ≤ ‖V‖*r*‖W‖ := by gcongr
    _ = (‖V‖*‖W‖)*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hκ hr

#print axioms lift_pow
#print axioms lift_inverse_pair
#print axioms lift_norm
end Qatlib.DiagonalSimilarityCandidate
