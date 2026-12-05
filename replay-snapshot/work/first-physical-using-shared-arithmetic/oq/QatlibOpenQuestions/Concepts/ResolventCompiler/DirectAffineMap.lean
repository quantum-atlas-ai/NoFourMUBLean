import QatlibOpenQuestions.Concepts.ResolventCompiler.ControlledDirectHamiltonian
import QatlibOpenQuestions.Concepts.ResolventCompiler.AffineMapWord
import QatlibOpenQuestions.Concepts.ResolventCompiler.LinearDiskMap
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
OQ source-PR candidate. The actual fixed affine map consumes the compiled
controlled Hamiltonian and retains its global scratch frame. It has a
constant normalization and uses the same public packet once. The spectral
window and the downstream DS preconditioner are not theorem premises hidden
inside a free inverse or a free controlled map.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
namespace Qatlib.DirectAffineMapCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate RationalBalanceDataCandidate
open FiniteBalanceFactorsCandidate SharedSkewDriftCandidate
open scoped Matrix.Norms.L2Operator

local instance spectatorsDecidableEq : DecidableEq DirectRawQueryLayoutCandidate.Spectators := inferInstance
local instance workDecidableEq (K : Type) [DecidableEq K] :
    DecidableEq (RawHamiltonianLayoutCandidate.Work K) := inferInstance
local instance ancillaDecidableEq (K : Type) [DecidableEq K] :
    DecidableEq (DirectRawHamiltonianCandidate.Ancilla K) := inferInstance

abbrev Port (K I : Type) := ControlledDirectHamiltonianCandidate.Port K I
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

noncomputable def program (t : ℚ) (seed : K) (P : Matrix I I ℂ) (parity : I → Bool) :
    List (AdjointStep (Port K I)) :=
  let body := ControlledDirectHamiltonianCandidate.program t seed P parity
  AffineMapWordCandidate.program ControlledDirectHamiltonianCandidate.frame body

noncomputable def frame (seed : K) : Matrix (Port K I) (Bool × I) ℂ :=
  ControlledDirectHamiltonianCandidate.frame*
    tagFrame false (encodingFiber (DirectRawHamiltonianCandidate.outputSeed seed))

theorem direct_affine_map (t : ℚ) (ht : 0 < t) (ht1 : t ≤ 1/8)
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (parity : I → Bool)
    (hPZ : P*DirectRawHamiltonianCandidate.paritySign parity=DirectRawHamiltonianCandidate.paritySign parity*P)
    (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hPA : P*A=A*P)
    (hAZ : (DirectRawHamiltonianCandidate.paritySign parity)ᴴ*A*DirectRawHamiltonianCandidate.paritySign parity= -A)
    (ξ : ℝ) (herr : ‖compress (encodingFiber seed) O (encodingFiber seed)-A‖ ≤ ξ) :
    let c := (packet t).rotation.1
    let N := RawStructuredSourceCandidate.actualBlock O seed P (DirectRawHamiltonianCandidate.paritySign parity)
    let H := paired (balanceMatrix c parity*N*inverseBalanceMatrix c parity)+(c : ℝ) • KnownGramPortCandidate.block parity
    let W := program t seed P parity
    let Q := loweredQuery (S := DirectRawQueryLayoutCandidate.Spectators) (controlOracle O)
    WellFormedAdjointCircuit W ∧
      BlockEncoding ((1 : Matrix (Bool × I) (Bool × I) ℂ)-(8*(c : ℝ)/9) • H)
        (evaluate Q W) (frame seed) (frame seed) (25/9) 0 ∧
      adjointQueryCount W=2 ∧ adjointGateCount W=32 ∧
      adjointQueryCount (adjointCircuit W)=2 ∧ adjointGateCount (adjointCircuit W)=32 := by
  try dsimp only
  let c := (packet t).rotation.1
  let N := RawStructuredSourceCandidate.actualBlock O seed P (DirectRawHamiltonianCandidate.paritySign parity)
  let H := paired (balanceMatrix c parity*N*inverseBalanceMatrix c parity)+(c : ℝ) • KnownGramPortCandidate.block parity
  let U := evaluate (DirectRawHamiltonianCandidate.query (controlOracle O))
    (DirectRawHamiltonianCandidate.program t seed P parity)
  let F := encodingFiber (I := Bool × I) (DirectRawHamiltonianCandidate.outputSeed seed)
  have hh := DirectRawHamiltonianCandidate.direct_raw_hamiltonian t ht ht1 O hO seed P hP parity hPZ A hA hPA hAZ ξ herr
  try dsimp only at hh
  have hencH : BlockEncoding H U F F (2/(c : ℝ)) 0 := hh.2.1
  have hc := ControlledDirectHamiltonianCandidate.controlled_direct_hamiltonian t ht ht1 O hO seed P hP parity
    hPZ A hA hPA hAZ ξ herr
  try dsimp only at hc
  rcases hc with ⟨hw,hL,hE,_,hq,hg,_,_⟩
  have hQ : loweredQuery (S := DirectRawQueryLayoutCandidate.Spectators) (controlOracle O) ∈ Matrix.unitaryGroup _ ℂ := by
    rw [loweredQuery_eq]
    exact suppliedQuery_unitary _ (controlOracle_unitary (parallelOracle_unitary hO))
  have he := AffineMapWordCandidate.affine_consumer _ hQ _ hw _ hL U hE F (encodingFiber_isIsometry _)
  have heq : H=(2/(c : ℝ)) • compress F U F := by
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hencH.error_le (norm_nonneg _)))
  have hcp : (0 : ℝ) < c := by exact_mod_cast (packet_parameters t ht ht1).1
  have hcancel : (c : ℝ)/2*(2/(c : ℝ))=1 := by field_simp
  have hcorner : compress F U F=((c : ℝ)/2) • H := by
    have hc' := congrArg (fun M : Matrix (Bool × I) (Bool × I) ℂ => ((c : ℝ)/2) • M) heq
    try dsimp only at hc'
    rw [smul_smul,hcancel,one_smul] at hc'
    exact hc'.symm
  rw [hcorner,smul_smul] at he
  have hcoef : (16/9 : ℝ)*((c : ℝ)/2)=8*(c : ℝ)/9 := by ring
  rw [hcoef] at he
  have hcounts := AffineMapWordCandidate.program_counts ControlledDirectHamiltonianCandidate.frame
    (ControlledDirectHamiltonianCandidate.program t seed P parity)
  have hq' : adjointQueryCount (program t seed P parity)=2 := hcounts.1.trans hq
  have hg' : adjointGateCount (program t seed P parity)=32 := hcounts.2.trans (by rw [hg])
  exact ⟨AffineMapWordCandidate.program_wellFormed _ hL _ hw,he,hq',hg',by simpa using! hq',by simpa using! hg'⟩

#print axioms direct_affine_map
end Qatlib.DirectAffineMapCandidate
