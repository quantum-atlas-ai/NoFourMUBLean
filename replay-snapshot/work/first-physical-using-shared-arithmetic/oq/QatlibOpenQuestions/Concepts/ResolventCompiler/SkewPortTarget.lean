import QatlibOpenQuestions.Concepts.ResolventCompiler.MergedPrimitivePort
import Mathlib.Analysis.Matrix.Order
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
/-!
OQ source-PR candidate. This proves the stated matrix-macro interface, with
supplied controlled source access and paid input accuracy. Known-gate synthesis
and the original pencil/CARE consumers retain their separate obligations.
-/
set_option autoImplicit false
namespace Qatlib.SkewPortTargetCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation CompletedSignalStabilityCandidate
open scoped ComplexOrder
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem pauliX_adjoint : PauliXᴴ=PauliX := by
  ext a b
  cases a <;> cases b <;> simp [PauliX,permMatrix,Matrix.conjTranspose_apply]

theorem pauliX_square : PauliX*PauliX=1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp pauliX_unitary
  change PauliXᴴ*PauliX=1 at h
  rwa [pauliX_adjoint] at h

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The original port flag is logical data, not a private success flag. -/
noncomputable def generator (A : Matrix I I ℂ) : Matrix (Bool × I) (Bool × I) ℂ :=
  (-Complex.I) • TensorGate PauliX A

noncomputable def finish : Matrix (Bool × I) (Bool × I) ℂ := TensorGate PauliX (1 : Matrix I I ℂ)

noncomputable def skewCompletion (A : Matrix I I ℂ) : Matrix (Bool × I) (Bool × I) ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ) A+TensorGate PauliX (positiveComplementSqrt (Aᴴ*A))

theorem generator_hermitian (A : Matrix I I ℂ) (hA : Aᴴ= -A) : (generator A).IsHermitian := by
  change (generator A)ᴴ=generator A
  rw [generator,Matrix.conjTranspose_smul,tensorGate_conjTranspose,pauliX_adjoint,hA]
  ext ⟨b,i⟩ ⟨c,j⟩
  simp [tensorGate_apply,Matrix.smul_apply,Matrix.neg_apply]

theorem generator_norm (A : Matrix I I ℂ) : ‖generator A‖ ≤ ‖A‖ := by
  rw [generator,norm_smul,l2_norm_tensorGate]
  simp only [norm_neg,Complex.norm_I,one_mul]
  exact (mul_le_mul_of_nonneg_right (l2_norm_unitary_le_one pauliX_unitary) (norm_nonneg A)).trans_eq
    (one_mul _)

theorem generator_sub (A B : Matrix I I ℂ) : generator (A-B)=generator A-generator B := by
  rw [generator,← tensorGate_sub_right,smul_sub]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem generator_real_smul (r : ℝ) (A : Matrix I I ℂ) : generator (r • A)=r • generator A := by
  ext ⟨b,i⟩ ⟨c,j⟩
  simp [generator,tensorGate_apply,Matrix.smul_apply,Complex.real_smul]
  ring

theorem generator_bias (r : ℝ) (A B : Matrix I I ℂ) :
    ‖r • generator A-generator B‖ ≤ ‖r • A-B‖ := by
  rw [← generator_real_smul,← generator_sub]
  exact generator_norm _

theorem generator_square (A : Matrix I I ℂ) (hA : Aᴴ= -A) :
    generator A*generator A=TensorGate (1 : Matrix Bool Bool ℂ) (Aᴴ*A) := by
  rw [generator,Matrix.smul_mul,Matrix.mul_smul,smul_smul,tensorGate_mul,pauliX_square,hA]
  ext ⟨b,i⟩ ⟨c,j⟩
  simp [tensorGate_apply,Matrix.smul_apply,Matrix.neg_apply]

theorem gram_cap (A : Matrix I I ℂ) (hAn : ‖A‖ ≤ 1/2) :
    ((1/4 : ℝ) • (1 : Matrix I I ℂ)-Aᴴ*A).PosSemidef := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hp := Matrix.posSemidef_conjTranspose_mul_self A
  have hn : ‖Aᴴ*A‖ ≤ (1/4 : ℝ) := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_mul hAn hAn (norm_nonneg A) (by norm_num)).trans_eq (by norm_num)
  have hh := (CStarAlgebra.norm_le_iff_le_algebraMap (Aᴴ*A) (by norm_num : (0 : ℝ) ≤ 1/4)
    hp.nonneg).mp hn
  simpa only [Algebra.algebraMap_eq_smul_one] using! (sub_nonneg.mpr hh).posSemidef

theorem complement_tensor (A : Matrix I I ℂ) (hAn : ‖A‖ ≤ 1/2) :
    positiveComplementSqrt (TensorGate (1 : Matrix Bool Bool ℂ) (Aᴴ*A))=
      TensorGate (1 : Matrix Bool Bool ℂ) (positiveComplementSqrt (Aᴴ*A)) := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  letI : CStarAlgebra (Matrix (Bool × I) (Bool × I) ℂ) := {}
  have hd := positive_complement_sqrt_bounds (Aᴴ*A) (1/4) (by norm_num) (by norm_num)
    (Matrix.posSemidef_conjTranspose_mul_self A) (gram_cap A hAn)
  have hp : (TensorGate (1 : Matrix Bool Bool ℂ) (positiveComplementSqrt (Aᴴ*A))).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hd.1
  apply CFC.sqrt_unique _ hp.nonneg
  rw [tensorGate_mul,Matrix.one_mul,hd.2.1,← tensorGate_sub_right,tensorGate_one]

theorem finish_completed (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hAn : ‖A‖ ≤ 1/2) :
    finish (I := I)*completed (generator A)=skewCompletion A := by
  rw [completed,generator_square A hA,complement_tensor A hAn]
  simp only [finish,skewCompletion,generator,Matrix.mul_add,Matrix.mul_smul,smul_smul,
    tensorGate_mul,pauliX_square,Matrix.one_mul]
  norm_num
  exact add_comm _ _

theorem skewCompletion_unitary (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hAn : ‖A‖ ≤ 1/2) :
    skewCompletion A ∈ Matrix.unitaryGroup (Bool × I) ℂ := by
  rw [← finish_completed A hA hAn]
  exact (Matrix.unitaryGroup (Bool × I) ℂ).mul_mem
    (tensorGate_unitary pauliX_unitary (Submonoid.one_mem _))
    (CompletedSignalCandidate.completed_signal_unitary _ _ (generator_hermitian A hA)
      ((generator_norm A).trans (hAn.trans (by norm_num))))

#print axioms finish_completed
#print axioms skewCompletion_unitary
end Qatlib.SkewPortTargetCandidate
