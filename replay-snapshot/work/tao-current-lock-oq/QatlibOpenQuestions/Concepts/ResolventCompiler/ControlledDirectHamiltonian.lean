import QatlibOpenQuestions.Concepts.ResolventCompiler.ControlledPublicSourceWord
import QatlibOpenQuestions.Concepts.ResolventCompiler.DirectRawQueryLayout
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
/-!
OQ source-PR candidate. Actual controlled access to the complete q=2/g=25
Hamiltonian word, obtained only from the original supplied controlled raw
source. One new zero scratch transports every old input, including dirty
old work. Neither the Hamiltonian branch nor the external control is fixed.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
namespace Qatlib.ControlledDirectHamiltonianCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate
open scoped Matrix.Norms.L2Operator

local instance spectatorsDecidableEq : DecidableEq DirectRawQueryLayoutCandidate.Spectators := inferInstance
local instance workDecidableEq (K : Type) [DecidableEq K] :
    DecidableEq (RawHamiltonianLayoutCandidate.Work K) := inferInstance
local instance ancillaDecidableEq (K : Type) [DecidableEq K] :
    DecidableEq (DirectRawHamiltonianCandidate.Ancilla K) := inferInstance

abbrev Port (K I : Type) := Extended (DirectRawQueryLayoutCandidate.Spectators × (K × I))
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

noncomputable def program (t : ℚ) (seed : K) (P : Matrix I I ℂ) (parity : I → Bool) :
    List (AdjointStep (Port K I)) :=
  let body := DirectRawHamiltonianCandidate.program t seed P parity
  ControlledPublicSourceWordCandidate.program (DirectRawQueryLayoutCandidate.sourceEquiv K I) body

noncomputable def frame : Matrix (Port K I) (Bool × DirectRawHamiltonianCandidate.Port K I) ℂ :=
  loweredFrame (DirectRawQueryLayoutCandidate.sourceEquiv K I)

theorem controlled_direct_hamiltonian (t : ℚ) (ht : 0 < t) (ht1 : t ≤ 1/8)
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (parity : I → Bool)
    (hPZ : P*DirectRawHamiltonianCandidate.paritySign parity=DirectRawHamiltonianCandidate.paritySign parity*P)
    (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hPA : P*A=A*P)
    (hAZ : (DirectRawHamiltonianCandidate.paritySign parity)ᴴ*A*DirectRawHamiltonianCandidate.paritySign parity= -A)
    (ξ : ℝ) (herr : ‖compress (encodingFiber seed) O (encodingFiber seed)-A‖ ≤ ξ) :
    let U := evaluate (DirectRawHamiltonianCandidate.query (controlOracle O))
      (DirectRawHamiltonianCandidate.program t seed P parity)
    let W := program t seed P parity
    let Q := loweredQuery (S := DirectRawQueryLayoutCandidate.Spectators) (controlOracle O)
    let F := frame (K := K) (I := I)
    WellFormedAdjointCircuit W ∧ IsIsometry F ∧
      evaluate Q W*F=F*controlOracle U ∧
      evaluate Q (adjointCircuit W)*F=F*controlOracle Uᴴ ∧
      adjointQueryCount W=2 ∧ adjointGateCount W=29 ∧
      adjointQueryCount (adjointCircuit W)=2 ∧ adjointGateCount (adjointCircuit W)=29 := by
  try dsimp only
  have hd := DirectRawHamiltonianCandidate.direct_raw_hamiltonian t ht ht1 O hO seed P hP parity
    hPZ A hA hPA hAZ ξ herr
  try dsimp only at hd
  rcases hd with ⟨hw,_,_,hq,hg,_,_⟩
  have hc := ControlledPublicSourceWordCandidate.controlled_consumer
    (DirectRawQueryLayoutCandidate.sourceEquiv K I) O hO
    (DirectRawHamiltonianCandidate.program t seed P parity) hw
  try dsimp only at hc
  rw [← DirectRawQueryLayoutCandidate.source_apply] at hc
  rcases hc with ⟨hW,hF,hE,hI,hq₁,hg₁,hq₂,hg₂⟩
  refine ⟨hW,hF,hE,hI,hq₁.trans hq,?_,hq₂.trans hq,?_⟩
  · exact hg₁.trans (by rw [hq,hg])
  · exact hg₂.trans (by rw [hq,hg])

#print axioms controlled_direct_hamiltonian
end Qatlib.ControlledDirectHamiltonianCandidate
