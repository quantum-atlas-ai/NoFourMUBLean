import QatlibOpenQuestions.Concepts.ResolventCompiler.GridControlledShift
import QatlibOpenQuestions.Concepts.ResolventCompiler.DyadicPreconditionerWord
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
/-! OQ source-PR candidate. The actual controlled input, public grid phase,
finite native QFT and independent two-sided flags produce Ctilde/4.
The grid-phase macro still has its separate production/decomposition fee.
Spectral invertibility and transport to ideal C remain separate evidence. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.FiniteGridPreconditionerCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open WholeWalkSourceLiftCandidate

variable {X H I : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def inputFrame (s : ℕ) (L : Matrix X (Bool × H) ℂ) (F : Matrix H I ℂ) :=
  CompiledFourArmShiftCandidate.successFrame (GridControlledShiftCandidate.controlFrame (K := Reg s) L)
    (parallelFrame (Reg s) F)

noncomputable def program (s b : ℕ) (Z : Matrix (Reg s) (Reg s) ℂ)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L) (F : Matrix H I ℂ) (body : List (AdjointStep X)) :=
  DyadicPreconditionerWordCandidate.program s b (inputFrame s L F)
    (GridControlledShiftCandidate.program Z L hL body)

theorem finite_preconditioner (s b : ℕ)
    (Q : Matrix X X ℂ) (hQ : Q ∈ Matrix.unitaryGroup X ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate Q body*L=L*controlOracle U)
    (Z : Matrix (Reg s) (Reg s) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Reg s) ℂ)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (M : Matrix I I ℂ)
    (hM : compress F U F=(9/25 : ℝ) • M) :
    let cs := program s b Z L hL F body
    let O := parallelOracle (J := Reg s) (parallelOracle (J := Reg s)
      (parallelOracle (J := Fin 4) (parallelOracle (J := Reg s) Q)))
    let R := tagFrame (ZeroStr s) (tagFrame (ZeroStr s) (inputFrame s L F))
    let T := DyadicHadamardFactorCandidate.factor s (DyadicPreconditionerWordCandidate.gridZero (I := I) s)
    let W := FramedNumericalFourierCandidate.matrix (I := I) s b
    let C := T*(W*(1-Matrix.kroneckerMap (· * ·) Z M)*Wᴴ)*T
    WellFormedAdjointCircuit cs ∧ BlockEncoding C (evaluate O cs) R R 4 0 ∧
      adjointQueryCount cs=adjointQueryCount body ∧
      adjointGateCount cs=adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+2*s ∧
      evaluate O (adjointCircuit cs)=(evaluate O cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+2*s := by
  try dsimp only
  have hs := GridControlledShiftCandidate.grid_shift Q hQ body hb L hL U hU he Z hZ F hF M hM
  try dsimp only at hs
  have hEq : 1-Matrix.kroneckerMap (· * ·) Z M=
      (4 : ℝ) • compress
        (CompiledFourArmShiftCandidate.successFrame (GridControlledShiftCandidate.controlFrame (K := Reg s) L)
          (parallelFrame (Reg s) F))
        (evaluate (parallelOracle (J := Fin 4) (parallelOracle (J := Reg s) Q))
          (GridControlledShiftCandidate.program Z L hL body))
        (CompiledFourArmShiftCandidate.successFrame (GridControlledShiftCandidate.controlFrame (K := Reg s) L)
          (parallelFrame (Reg s) F)) := sub_eq_zero.mp (norm_le_zero_iff.mp hs.2.1.error_le)
  have hc : compress (inputFrame s L F)
      (evaluate (parallelOracle (J := Fin 4) (parallelOracle (J := Reg s) Q))
        (GridControlledShiftCandidate.program Z L hL body)) (inputFrame s L F)=
      (1/4 : ℝ) • (1-Matrix.kroneckerMap (· * ·) Z M) := by
    rw [hEq]
    norm_num [smul_smul]
    rfl
  have hp := DyadicPreconditionerWordCandidate.actual_preconditioner s b
    (parallelOracle (J := Fin 4) (parallelOracle (J := Reg s) Q))
    (parallelOracle_unitary (parallelOracle_unitary hQ)) _ hs.1 (inputFrame s L F) hs.2.1.left_isometry
  try dsimp only at hp
  have hec := hp.2.1.encoded
  rw [hc] at hec
  simp only [Matrix.mul_smul,Matrix.smul_mul] at hec
  have hq := hp.2.2.1.trans hs.2.2.1
  have hg := hp.2.2.2.1.trans (by rw [hs.2.2.2.1])
  refine ⟨hp.1,⟨hp.2.1.unitary,hp.2.1.left_isometry,hp.2.1.right_isometry,by norm_num,le_rfl,?_⟩,
    hq,hg,evaluate_adjointCircuit _ _,?_,?_⟩
  · dsimp only [program]
    rw [hec]
    norm_num [smul_smul]
  · simpa only [adjointQueryCount_adjointCircuit] using! hq
  · simpa only [adjointGateCount_adjointCircuit] using! hg

#print axioms finite_preconditioner
end Qatlib.FiniteGridPreconditionerCandidate
