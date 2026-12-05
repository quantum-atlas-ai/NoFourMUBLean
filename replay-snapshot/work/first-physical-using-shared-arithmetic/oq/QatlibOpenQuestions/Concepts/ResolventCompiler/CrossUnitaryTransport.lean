import QatlibOpenQuestions.Concepts.ResolventCompiler.SkewOddCrossBlock
import QatlibOpenQuestions.Concepts.ResolventCompiler.SquareSingularCoordinates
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
/-! OQ source-PR candidate. Left/right SVD coordinates conjugate the
entire skew drift by a parity-preserving unitary. Public balancing
diagonals commute with this proof-only change of coordinates. -/
set_option autoImplicit false
namespace Qatlib.CrossUnitaryTransportCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation SkewOddCrossBlockCandidate
open FiniteBalanceFactorsCandidate

variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def basis (U V : Matrix J J ℂ) : Matrix (Bool × J) (Bool × J) ℂ :=
  select (fun b : Bool => if b then V else U)

theorem basis_unitary (U V : Matrix J J ℂ)
    (hU : U ∈ Matrix.unitaryGroup J ℂ) (hV : V ∈ Matrix.unitaryGroup J ℂ) :
    basis U V ∈ Matrix.unitaryGroup (Bool × J) ℂ := by
  change select (fun b : Bool => if b then V else U) ∈ Matrix.unitaryGroup (Bool × J) ℂ
  apply Qatlib.Concepts.BlockEncoding.LCU.select_unitary (fun b : Bool => if b then V else U)
  intro b
  cases b <;> assumption

noncomputable def blockEntry (N : Matrix (Bool × J) (Bool × J) ℂ) (b d : Bool) : Matrix J J ℂ :=
  fun k l => N (b,k) (d,l)

omit [DecidableEq J] in
theorem select_sandwich_entry (U : Bool → Matrix J J ℂ)
    (N : Matrix (Bool × J) (Bool × J) ℂ) (b d : Bool) (i j : J) :
    (select U*N*(select U)ᴴ) (b,i) (d,j)=
      (U b*blockEntry N b d*(U d)ᴴ) i j := by
  rw [parallel_select_adjoint]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,select,ite_mul,mul_ite,
    Matrix.conjTranspose_apply,Finset.sum_mul,blockEntry]

theorem skew_conjugation (U V B : Matrix J J ℂ) :
    basis U V*skewBlock B*(basis U V)ᴴ=skewBlock (U*B*Vᴴ) := by
  ext ⟨b,i⟩ ⟨d,j⟩
  rw [basis,select_sandwich_entry]
  cases b <;> cases d
  · change (U*(0 : Matrix J J ℂ)*Uᴴ) i j=0
    simp
  · rfl
  · change (V*(-Bᴴ)*Uᴴ) i j= -(starRingEnd ℂ) ((U*B*Vᴴ) j i)
    have he : V*(-Bᴴ)*Uᴴ=-(U*B*Vᴴ)ᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
    rw [he]
    rfl
  · change (V*(0 : Matrix J J ℂ)*Vᴴ) i j=0
    simp

theorem parity_diagonal_commute (z : Bool → ℂ) (U : Bool → Matrix J J ℂ) :
    Matrix.diagonal (fun x : Bool × J => z x.1)*select U=
      select U*Matrix.diagonal (fun x : Bool × J => z x.1) := by
  classical
  ext ⟨b,i⟩ ⟨d,j⟩
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,select]
  by_cases h : b=d
  · subst d
    simp [mul_comm]
  · simp [h]

theorem balance_commute (c : ℚ) (U V : Matrix J J ℂ) :
    balanceMatrix c Prod.fst*basis U V=basis U V*balanceMatrix c Prod.fst ∧
      inverseBalanceMatrix c Prod.fst*basis U V=basis U V*inverseBalanceMatrix c Prod.fst := by
  constructor
  · exact parity_diagonal_commute
      (fun b => if b then ((Real.sqrt (c : ℝ))⁻¹ : ℝ) else Real.sqrt (c : ℝ))
      (fun b => if b then V else U)
  · exact parity_diagonal_commute
      (fun b => if b then (Real.sqrt (c : ℝ) : ℝ) else ((Real.sqrt (c : ℝ))⁻¹ : ℝ))
      (fun b => if b then V else U)

#print axioms skew_conjugation
#print axioms balance_commute
end Qatlib.CrossUnitaryTransportCandidate
