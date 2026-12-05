import QatlibOpenQuestions.Concepts.ResolventCompiler.DyadicHadamardFactor
import QatlibOpenQuestions.Concepts.ResolventCompiler.FramedNumericalFourier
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
/-! OQ source-PR candidate. A literal finite Fourier sandwich and two
independent fresh Hadamard registers realize T Qtilde A Qtilde† T. This
uses the pinned finite native phase backend, with its classical bit-cost
limitation retained; it does not substitute the new half-angle table. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.DyadicPreconditionerWordCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open FramedFreshKnownFactorCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

def gridZero (s : ℕ) : Reg s × I → Bool := fun x => decide (x.1=ZeroStr s)

noncomputable def right (s b : ℕ) (F : Matrix H (Reg s × I) ℂ) (body : List (AdjointStep H)) :=
  rightProgram F (DyadicHadamardFactorCandidate.gates s (gridZero s))
    (FramedNumericalFourierCandidate.program s b F body)

noncomputable def program (s b : ℕ) (F : Matrix H (Reg s × I) ℂ) (body : List (AdjointStep H)) :=
  leftProgram (tagFrame (ZeroStr s) F) (DyadicHadamardFactorCandidate.gates s (gridZero s))
    (right s b F body)

theorem actual_preconditioner (s b : ℕ)
    (Q : Matrix H H ℂ) (hQ : Q ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (F : Matrix H (Reg s × I) ℂ) (hF : IsIsometry F) :
    let cs := program s b F body
    let O := parallelOracle (J := Reg s) (parallelOracle (J := Reg s) Q)
    let R := tagFrame (ZeroStr s) (tagFrame (ZeroStr s) F)
    let A := compress F (evaluate Q body) F
    let T := DyadicHadamardFactorCandidate.factor s (gridZero (I := I) s)
    let W := FramedNumericalFourierCandidate.matrix (I := I) s b
    WellFormedAdjointCircuit cs ∧
      ProjectedUnitaryEncoding (T*(W*A*Wᴴ)*T) (evaluate O cs) R R ∧
      adjointQueryCount cs=adjointQueryCount body ∧
      adjointGateCount cs=adjointGateCount body+2*FramedNumericalFourierCandidate.gateBound s+2*s ∧
      evaluate O (adjointCircuit cs)=(evaluate O cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=adjointGateCount body+2*FramedNumericalFourierCandidate.gateBound s+2*s := by
  try dsimp only
  have hf := FramedNumericalFourierCandidate.actual_fourier_conjugation s b Q hQ body hb F hF
  try dsimp only at hf
  have hr := DyadicHadamardFactorCandidate.factor_words s (gridZero (I := I) s) Q hQ
    (FramedNumericalFourierCandidate.program s b F body) hf.1 F hF
  try dsimp only at hr
  rcases hr with ⟨hwr,_,her,_,hqr,_,hgr,_⟩
  have hl := DyadicHadamardFactorCandidate.factor_words s (gridZero (I := I) s)
    (parallelOracle (J := Reg s) Q) (parallelOracle_unitary hQ)
    (right s b F body) hwr (tagFrame (ZeroStr s) F) her.left_isometry
  try dsimp only at hl
  rcases hl with ⟨_,hwl,_,hel,_,hql,_,hgl⟩
  dsimp only [right] at hel hql hgl
  rw [her.encoded,hf.2.1.encoded] at hel
  have hq : adjointQueryCount (program s b F body)=adjointQueryCount body :=
    hql.trans (hqr.trans hf.2.2.1)
  have hg : adjointGateCount (program s b F body)=
      adjointGateCount body+2*FramedNumericalFourierCandidate.gateBound s+2*s := by
    exact hgl.trans (by rw [hgr,hf.2.2.2.1]; omega)
  refine ⟨hwl,?_,hq,hg,evaluate_adjointCircuit _ _,?_,?_⟩
  · simpa only [Matrix.mul_assoc] using! hel
  · simpa only [adjointQueryCount_adjointCircuit] using! hq
  · simpa only [adjointGateCount_adjointCircuit] using! hg

#print axioms actual_preconditioner
end Qatlib.DyadicPreconditionerWordCandidate
