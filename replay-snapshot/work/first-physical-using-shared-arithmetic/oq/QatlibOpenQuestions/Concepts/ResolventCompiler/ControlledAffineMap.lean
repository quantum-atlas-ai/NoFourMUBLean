import QatlibOpenQuestions.Concepts.ResolventCompiler.DirectAffineLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.LoweredQueryLayout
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
OQ source-PR candidate. Controlled access to the full tensor affine-map word,
including arbitrary old dirty flags, paid using the original supplied C O.
Only the newest global AND scratch is initialized for this transport.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
namespace Qatlib.ControlledAffineMapCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate
open scoped Matrix.Norms.L2Operator

abbrev Spectators := (Bool × Bool) × DirectRawQueryLayoutCandidate.Spectators
abbrev Port (K I : Type) := Extended (Spectators × (K × I))

local instance spectatorsDecidableEq : DecidableEq Spectators := inferInstance
local instance workDecidableEq (K : Type) [DecidableEq K] : DecidableEq (DirectAffineLayoutCandidate.Work K) := inferInstance

def sourceEquiv (K I : Type) : Spectators × (Bool × (K × I)) ≃ DirectAffineLayoutCandidate.Work K × (Bool × I) :=
  (LoweredQueryLayoutCandidate.sourceEquiv DirectRawQueryLayoutCandidate.Spectators (K × I)).trans
    (DirectAffineLayoutCandidate.tensorEquiv K I)

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem source_apply (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    relabelGate (DirectAffineLayoutCandidate.tensorEquiv K I)
      (loweredQuery (S := DirectRawQueryLayoutCandidate.Spectators) C)=(layout (sourceEquiv K I)).apply C := by
  rw [LoweredQueryLayoutCandidate.source_apply]
  change relabelGate (DirectAffineLayoutCandidate.tensorEquiv K I)
    (relabelGate (LoweredQueryLayoutCandidate.sourceEquiv DirectRawQueryLayoutCandidate.Spectators (K × I))
      (parallelOracle (J := Spectators) C))=_
  rw [relabelGate_trans]
  rfl

noncomputable def program (t : ℚ) (seed : K) (P : Matrix I I ℂ) (parity : I → Bool) :
    List (AdjointStep (Port K I)) :=
  ControlledPublicSourceWordCandidate.program (sourceEquiv K I) (DirectAffineLayoutCandidate.program t seed P parity)

theorem controlled_affine_map (t : ℚ) (ht : 0 < t) (ht1 : t ≤ 1/8)
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (parity : I → Bool)
    (hPZ : P*DirectRawHamiltonianCandidate.paritySign parity=DirectRawHamiltonianCandidate.paritySign parity*P)
    (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hPA : P*A=A*P)
    (hAZ : (DirectRawHamiltonianCandidate.paritySign parity)ᴴ*A*DirectRawHamiltonianCandidate.paritySign parity= -A)
    (ξ : ℝ) (herr : ‖compress (encodingFiber seed) O (encodingFiber seed)-A‖ ≤ ξ) :
    let U := evaluate ((layout (sourceEquiv K I)).apply (controlOracle O))
      (DirectAffineLayoutCandidate.program t seed P parity)
    let W := program t seed P parity
    let Q := loweredQuery (S := Spectators) (controlOracle O)
    let F := loweredFrame (sourceEquiv K I)
    WellFormedAdjointCircuit W ∧ IsIsometry F ∧
      evaluate Q W*F=F*controlOracle U ∧
      evaluate Q (adjointCircuit W)*F=F*controlOracle Uᴴ ∧
      adjointQueryCount W=2 ∧ adjointGateCount W=36 ∧
      adjointQueryCount (adjointCircuit W)=2 ∧ adjointGateCount (adjointCircuit W)=36 := by
  try dsimp only
  have hd := DirectAffineMapCandidate.direct_affine_map t ht ht1 O hO seed P hP parity hPZ A hA hPA hAZ ξ herr
  try dsimp only at hd
  rcases hd with ⟨hw,_,hq,hg,_,_⟩
  have hwt : WellFormedAdjointCircuit (DirectAffineLayoutCandidate.program t seed P parity) :=
    (relabelWiring (DirectAffineLayoutCandidate.tensorEquiv K I)).word_wellFormed _ hw
  have hh := (relabelWiring (DirectAffineLayoutCandidate.tensorEquiv K I)).word_counts
    (DirectAffineMapCandidate.program t seed P parity)
  have hqt : adjointQueryCount (DirectAffineLayoutCandidate.program t seed P parity)=2 := hh.1.trans hq
  have hgt : adjointGateCount (DirectAffineLayoutCandidate.program t seed P parity)=32 := hh.2.trans hg
  have hc := ControlledPublicSourceWordCandidate.controlled_consumer (sourceEquiv K I) O hO _ hwt
  try dsimp only at hc
  rcases hc with ⟨hW,hF,hE,hI,hq₁,hg₁,hq₂,hg₂⟩
  refine ⟨hW,hF,hE,hI,hq₁.trans hqt,?_,hq₂.trans hqt,?_⟩
  · exact hg₁.trans (by rw [hqt,hgt])
  · exact hg₂.trans (by rw [hqt,hgt])

#print axioms source_apply
#print axioms controlled_affine_map
end Qatlib.ControlledAffineMapCandidate
