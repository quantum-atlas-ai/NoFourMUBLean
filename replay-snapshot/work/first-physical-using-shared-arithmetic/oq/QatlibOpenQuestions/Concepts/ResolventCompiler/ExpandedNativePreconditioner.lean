import QatlibOpenQuestions.Concepts.ResolventCompiler.ExpandedGridShift
import QatlibOpenQuestions.Concepts.ResolventCompiler.ExactPreconditionerComposition
import QatlibOpenQuestions.Concepts.ResolventCompiler.NumericalGridPreconditioner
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
/-! OQ source-PR candidate. The finite native grid phase list is now
expanded inside the actual four-arm shift before the QFT/T composition.
All s arm-controlled phase factors are paid in both word directions. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.ExpandedNativePreconditionerCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate WholeWalkSourceLiftCandidate

variable {X H I : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def program (s b : ℕ) (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (F : Matrix H I ℂ) (body : List (AdjointStep X)) :=
  DyadicPreconditionerWordCandidate.program s b (FiniteGridPreconditionerCandidate.inputFrame s L F)
    (ExpandedGridShiftCandidate.program (DyadicGridPhaseCandidate.gates s b) L hL body)

theorem native_preconditioner (s b : ℕ)
    (Q : Matrix X X ℂ) (hQ : Q ∈ Matrix.unitaryGroup X ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate Q body*L=L*controlOracle U)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (M : Matrix I I ℂ)
    (hM : compress F U F=(9/25 : ℝ) • M) :
    let cs := program s b L hL F body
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
      adjointGateCount cs=adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+3*s ∧
      evaluate O (adjointCircuit cs)=(evaluate O cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+3*s := by
  try dsimp only
  have hs := ExpandedGridShiftCandidate.grid_shift Q hQ body hb L hL U hU he
    (DyadicGridPhaseCandidate.gates s b) (DyadicGridPhaseCandidate.gates_unitary s b) F hF M hM
  try dsimp only at hs
  rw [DyadicGridPhaseCandidate.gates_product,DyadicGridPhaseCandidate.gates_length] at hs
  have hp := ExactPreconditionerCompositionCandidate.compose s b
    (parallelOracle (J := Fin 4) (parallelOracle (J := Reg s) Q))
    (parallelOracle_unitary (parallelOracle_unitary hQ)) _ hs.1
    (FiniteGridPreconditionerCandidate.inputFrame s L F) _ 4 hs.2.1
  try dsimp only at hp
  have hq : adjointQueryCount (program s b L hL F body)=adjointQueryCount body := hp.2.2.1.trans hs.2.2.1
  have hg : adjointGateCount (program s b L hL F body)=
      adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+3*s := by
    exact hp.2.2.2.1.trans (by rw [hs.2.2.2.1]; omega)
  have hn : ‖M‖ ≤ 25/9 := by
    have hc := l2_norm_compress_le_one hF hU hF
    rw [hM,norm_smul] at hc
    norm_num at hc
    linarith
  have hec := GridPreconditionerPerturbationCandidate.native_error s b M hn
  try dsimp only at hec
  refine ⟨hp.1,hp.2.1,hec,?_,hq,hg,evaluate_adjointCircuit _ _,?_,?_⟩
  · refine ⟨hp.2.1.unitary,hp.2.1.left_isometry,hp.2.1.right_isometry,
      hp.2.1.normalization_pos,by positivity,?_⟩
    have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hp.2.1.error_le)
    dsimp only [program]
    rw [← heq]
    simpa only [norm_sub_rev] using! hec
  · simpa only [adjointQueryCount_adjointCircuit] using! hq
  · simpa only [adjointGateCount_adjointCircuit] using! hg

#print axioms native_preconditioner
end Qatlib.ExpandedNativePreconditionerCandidate
