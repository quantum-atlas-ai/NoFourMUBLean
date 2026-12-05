import QatlibOpenQuestions.Concepts.ResolventCompiler.DirectRawHamiltonian
import QatlibOpenQuestions.Concepts.ResolventCompiler.CrossSingularWindow
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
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
/-! OQ source-PR candidate. Exact skew/odd structure determines the
entire paired drift from one cross block. Compression controls its
physical mismatch on the full paired space, including padding. -/
set_option autoImplicit false
namespace Qatlib.SkewOddCrossBlockCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation DirectRawHamiltonianCandidate

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Matrix.Norms.L2Operator

noncomputable def cross (N : Matrix (Bool × J) (Bool × J) ℂ) : Matrix J J ℂ :=
  fun i j => N (false,i) (true,j)
noncomputable def skewBlock (B : Matrix J J ℂ) : Matrix (Bool × J) (Bool × J) ℂ :=
  fun x y => if x.1 then (if y.1 then 0 else -(starRingEnd ℂ) (B y.2 x.2))
    else (if y.1 then B x.2 y.2 else 0)

theorem diagonal_zero (N : Matrix (Bool × J) (Bool × J) ℂ)
    (hodd : paritySign Prod.fst*N=-(N*paritySign Prod.fst)) (b : Bool) (i j : J) :
    N (b,i) (b,j)=0 := by
  have h := congrArg (fun M => M (b,i) (b,j)) hodd
  cases b
  · simp [paritySign,Matrix.diagonal_mul,Matrix.mul_diagonal] at h
    linear_combination (1/2 : ℂ)*h
  · simp [paritySign,Matrix.diagonal_mul,Matrix.mul_diagonal] at h
    linear_combination (-1/2 : ℂ)*h

theorem reconstruction (N : Matrix (Bool × J) (Bool × J) ℂ) (hskew : Nᴴ= -N)
    (hodd : paritySign Prod.fst*N=-(N*paritySign Prod.fst)) : N=skewBlock (cross N) := by
  ext ⟨b,i⟩ ⟨d,j⟩
  cases b <;> cases d
  · exact diagonal_zero N hodd false i j
  · rfl
  · have h := congrArg (fun M => M (true,i) (false,j)) hskew
    simp only [Matrix.conjTranspose_apply,Matrix.neg_apply] at h
    change (starRingEnd ℂ) (N (false,j) (true,i))= -N (true,i) (false,j) at h
    change N (true,i) (false,j)=-(starRingEnd ℂ) (N (false,j) (true,i))
    linear_combination h
  · exact diagonal_zero N hodd true i j

theorem cross_compression (N : Matrix (Bool × J) (Bool × J) ℂ) :
    cross N=compress (encodingFiber false) N (encodingFiber true) := by
  ext i j
  simp [cross,compress,encodingFiber,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,ite_and,apply_ite]

theorem cross_norm (N : Matrix (Bool × J) (Bool × J) ℂ) : ‖cross N‖ ≤ ‖N‖ := by
  have hl : ‖(encodingFiber (I := J) false : Matrix (Bool × J) J ℂ)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le (encodingFiber_isIsometry false)
  have hr : ‖(encodingFiber (I := J) true : Matrix (Bool × J) J ℂ)‖ ≤ 1 :=
    isometry_norm_le (encodingFiber_isIsometry true)
  rw [cross_compression]
  change ‖(encodingFiber false)ᴴ*N*encodingFiber true‖ ≤ ‖N‖
  calc
    _ ≤ ‖(encodingFiber (I := J) false : Matrix (Bool × J) J ℂ)ᴴ*N‖*
        ‖(encodingFiber (I := J) true : Matrix (Bool × J) J ℂ)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(encodingFiber (I := J) false : Matrix (Bool × J) J ℂ)ᴴ‖*‖N‖)*
        ‖(encodingFiber (I := J) true : Matrix (Bool × J) J ℂ)‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1*‖N‖*1 := by gcongr
    _ = ‖N‖ := by ring

theorem cross_error (N A : Matrix (Bool × J) (Bool × J) ℂ) (ξ : ℝ) (herr : ‖N-A‖ ≤ ξ) :
    ‖cross N-cross A‖ ≤ ξ := by
  have he : cross N-cross A=cross (N-A) := rfl
  rw [he]
  exact (cross_norm (N-A)).trans herr

theorem identity_error (N A : Matrix (Bool × J) (Bool × J) ℂ) (E : Matrix J J ℂ)
    (t ξ : ℝ) (ht : 0 ≤ t) (herr : ‖N-A‖ ≤ ξ) (hE : ‖E‖ ≤ 1/64)
    (hA : cross A=(t : ℂ) • (1+E)) :
    ‖cross N-(t : ℂ) • (1 : Matrix J J ℂ)‖ ≤ ξ+t/64 := by
  have he : cross N-(t : ℂ) • (1 : Matrix J J ℂ)=
      (cross N-cross A)+(t : ℂ) • E := by rw [hA,smul_add]; abel
  have hn : ‖(t : ℂ) • E‖ ≤ t/64 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    nlinarith [mul_le_mul_of_nonneg_left hE ht]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (cross_error N A ξ herr) hn)

theorem physical_singular_window (N A : Matrix (Bool × J) (Bool × J) ℂ) (E : Matrix J J ℂ)
    (t ξ : ℝ) (ht : 0 < t) (herr : ‖N-A‖ ≤ ξ) (hE : ‖E‖ ≤ 1/64)
    (hA : cross A=(t : ℂ) • (1+E)) (hξ : ξ ≤ t/1024) (i : Fin (Fintype.card J)) :
    0 < matrixSingularValues (cross N) i ∧ 15*t/16 ≤ matrixSingularValues (cross N) i ∧
      matrixSingularValues (cross N) i ≤ 17*t/16 :=
  CrossSingularWindowCandidate.positive_window (cross N) t (ξ+t/64) ht
    (identity_error N A E t ξ ht.le herr hE hA) (by linarith) i

#print axioms reconstruction
#print axioms cross_error
#print axioms physical_singular_window
end Qatlib.SkewOddCrossBlockCandidate
