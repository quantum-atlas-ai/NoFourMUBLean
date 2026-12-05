import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteGridPreconditioner
import QatlibOpenQuestions.Concepts.ResolventCompiler.GridPreconditionerPerturbation
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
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
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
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
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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
/-! OQ source-PR candidate. The actual finite native grid/QFT word is an
approximate encoding of the ideal preconditioner at scale4. Its exact
actual corner, known-macro ledger and literal adjoint stay explicit.
The s grid phases have not yet been expanded inside the shift macro. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.NumericalGridPreconditionerCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate WholeWalkSourceLiftCandidate

variable {X H I : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem native_preconditioner (s b : ℕ)
    (Q : Matrix X X ℂ) (hQ : Q ∈ Matrix.unitaryGroup X ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate Q body*L=L*controlOracle U)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (M : Matrix I I ℂ)
    (hM : compress F U F=(9/25 : ℝ) • M) :
    let cs := FiniteGridPreconditionerCandidate.program s b (DyadicGridPhaseCandidate.matrix s b) L hL F body
    let O := parallelOracle (J := Reg s) (parallelOracle (J := Reg s)
      (parallelOracle (J := Fin 4) (parallelOracle (J := Reg s) Q)))
    let R := tagFrame (ZeroStr s) (tagFrame (ZeroStr s) (FiniteGridPreconditionerCandidate.inputFrame s L F))
    let T := DyadicHadamardFactorCandidate.factor s (DyadicPreconditionerWordCandidate.gridZero (I := I) s)
    let W := FramedNumericalFourierCandidate.matrix (I := I) s b
    let W₀ := GridPreconditionerPerturbationCandidate.idealFourier (I := I) s
    let C := T*(W*(1-Matrix.kroneckerMap (· * ·) (DyadicGridPhaseCandidate.matrix s b) M)*Wᴴ)*T
    let C₀ := T*(W₀*(1-Matrix.kroneckerMap (· * ·) (DyadicGridPhaseCandidate.ideal s) M)*W₀ᴴ)*T
    let η := ((25 : ℝ)*s+68*FramedNumericalFourierCandidate.gateBound s)/(9*(2 : ℝ)^b)
    WellFormedAdjointCircuit cs ∧ BlockEncoding C (evaluate O cs) R R 4 0 ∧
      ‖C-C₀‖ ≤ η ∧ BlockEncoding C₀ (evaluate O cs) R R 4 η ∧
      adjointQueryCount cs=adjointQueryCount body ∧
      adjointGateCount cs=adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+2*s ∧
      evaluate O (adjointCircuit cs)=(evaluate O cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+2*s := by
  try dsimp only
  have hn : ‖M‖ ≤ 25/9 := by
    have hc := l2_norm_compress_le_one hF hU hF
    rw [hM,norm_smul] at hc
    norm_num at hc
    linarith
  have hp := FiniteGridPreconditionerCandidate.finite_preconditioner s b Q hQ body hb L hL U hU he
    (DyadicGridPhaseCandidate.matrix s b) (DyadicGridPhaseCandidate.matrix_unitary s b) F hF M hM
  try dsimp only at hp
  have hec := GridPreconditionerPerturbationCandidate.native_error s b M hn
  try dsimp only at hec
  refine ⟨hp.1,hp.2.1,hec,?_,hp.2.2⟩
  refine ⟨hp.2.1.unitary,hp.2.1.left_isometry,hp.2.1.right_isometry,
    hp.2.1.normalization_pos,by positivity,?_⟩
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hp.2.1.error_le)
  rw [← heq]
  simpa only [norm_sub_rev] using! hec

#print axioms native_preconditioner
end Qatlib.NumericalGridPreconditionerCandidate
