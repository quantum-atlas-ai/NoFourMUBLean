import QatlibOpenQuestions.Concepts.ResolventCompiler.DiagonalSimilarity
import QatlibOpenQuestions.Concepts.ResolventCompiler.UnitaryGraphTransport
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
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

/-! OQ source-PR candidate. Real diagonal data in a fixed unitary basis
give positive factors, spectral floors and dimension-free norm bounds.
The basis is proof evidence for the CARE perturbation argument. -/
set_option autoImplicit false
namespace Qatlib.UnitaryRealDiagonalCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable def lift (U : Matrix I I ℂ) (f : I → ℝ) : Matrix I I ℂ :=
  U*Matrix.diagonal (fun i => (f i : ℂ))*Uᴴ

theorem unitary_pair (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    Uᴴ*U=1 ∧ U*Uᴴ=1 := by
  exact ⟨by simpa only [Matrix.star_eq_conjTranspose] using! Matrix.mem_unitaryGroup_iff'.mp hU,
    by simpa only [Matrix.star_eq_conjTranspose] using! Matrix.mem_unitaryGroup_iff.mp hU⟩

theorem lift_adjoint (U : Matrix I I ℂ) (f : I → ℝ) : (lift U f)ᴴ=lift U f := by
  have hd : (Matrix.diagonal (fun i => (f i : ℂ)))ᴴ=Matrix.diagonal (fun i => (f i : ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.conjTranspose_apply,hij,Ne.symm]
  simp only [lift,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hd,Matrix.mul_assoc]

theorem lift_mul (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (f g : I → ℝ) :
    lift U f*lift U g=lift U (fun i => f i*g i) := by
  have h := DiagonalSimilarityCandidate.lift_mul U Uᴴ (unitary_pair U hU).1
    (fun i => (f i : ℂ)) (fun i => (g i : ℂ))
  simpa only [lift,DiagonalSimilarityCandidate.lift,Complex.ofReal_mul] using! h

theorem lift_add (U : Matrix I I ℂ) (f g : I → ℝ) :
    lift U f+lift U g=lift U (fun i => f i+g i) := by
  have hd : Matrix.diagonal (fun i => ((f i+g i : ℝ) : ℂ))=
      Matrix.diagonal (fun i => (f i : ℂ))+Matrix.diagonal (fun i => (g i : ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [hij]
  simp only [lift,hd,Matrix.mul_add,Matrix.add_mul]

theorem lift_sub (U : Matrix I I ℂ) (f g : I → ℝ) :
    lift U f-lift U g=lift U (fun i => f i-g i) := by
  have h := DiagonalSimilarityCandidate.lift_sub U Uᴴ (fun i => (f i : ℂ)) (fun i => (g i : ℂ))
  simpa only [lift,DiagonalSimilarityCandidate.lift,Complex.ofReal_sub] using! h

theorem lift_smul (U : Matrix I I ℂ) (f : I → ℝ) (a : ℝ) :
    a • lift U f=lift U (fun i => a*f i) := by
  have hd : Matrix.diagonal (fun i => ((a*f i : ℝ) : ℂ))=a • Matrix.diagonal (fun i => (f i : ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [hij,Matrix.smul_apply,Complex.real_smul]
  simp only [lift,hd,Matrix.mul_smul,Matrix.smul_mul]

theorem lift_const (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (a : ℝ) :
    lift U (fun _ => a)=a • (1 : Matrix I I ℂ) := by
  have hd : Matrix.diagonal (fun _ : I => (a : ℂ))=a • (1 : Matrix I I ℂ) := by
    ext i j
    by_cases hij : i=j <;> simp [hij,Matrix.smul_apply,Complex.real_smul]
  rw [lift,hd,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,(unitary_pair U hU).2]

theorem lift_positive (U : Matrix I I ℂ) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (lift U f).PosSemidef := by
  have hd : (Matrix.diagonal (fun i => (f i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hf i))
  exact hd.mul_mul_conjTranspose_same U

theorem lift_floor (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (f : I → ℝ) (a : ℝ) (hf : ∀ i, a ≤ f i) :
    (lift U f-a • (1 : Matrix I I ℂ)).PosSemidef := by
  rw [← lift_const U hU a,lift_sub]
  exact lift_positive U _ (fun i => sub_nonneg.mpr (hf i))

theorem lift_norm (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (f : I → ℝ) (r : ℝ) (hr : 0 ≤ r) (hf : ∀ i, |f i| ≤ r) : ‖lift U f‖ ≤ r := by
  have hd : ‖Matrix.diagonal (fun i => (f i : ℂ))‖ ≤ r := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hr).2
    intro i
    simpa only [Complex.norm_real,Real.norm_eq_abs] using! hf i
  exact (UnitaryGraphTransportCandidate.conjugate_norm_le U _ hU).trans hd

theorem lift_inverse (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (f : I → ℝ) (hf : ∀ i, f i≠0) :
    lift U f*lift U (fun i => (f i)⁻¹)=1 ∧ lift U (fun i => (f i)⁻¹)*lift U f=1 := by
  have h := DiagonalSimilarityCandidate.lift_inverse_pair U Uᴴ (unitary_pair U hU).2 (unitary_pair U hU).1
    (fun i => (f i : ℂ)) (fun i => Complex.ofReal_ne_zero.mpr (hf i))
  simpa only [lift,DiagonalSimilarityCandidate.lift,Complex.ofReal_inv] using! h

#print axioms lift_floor
#print axioms lift_norm
#print axioms lift_inverse
end Qatlib.UnitaryRealDiagonalCandidate
