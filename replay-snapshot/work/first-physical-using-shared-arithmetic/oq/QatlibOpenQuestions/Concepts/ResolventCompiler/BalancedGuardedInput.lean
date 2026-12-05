import QatlibOpenQuestions.Concepts.ResolventCompiler.BalancedKnownWord
import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedTensorLayout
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
OQ source-PR candidate. Public coordinate layouts preserve all work; counted
source words remain explicit. Known-factor production, controlled implementation
and finite synthesis are paid input obligations, distinct from macro counts.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8192
namespace Qatlib.BalancedGuardedInputCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open GuardedTensorLayoutCandidate GuardedSourceCompilerCandidate SkewQueryLayoutCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate
open GainCalibrationCandidate MergedPortBudgetCandidate
open scoped Matrix.Norms.L2Operator

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype
local instance workDecidableEq (p : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Work p K) := inferInstance
local instance ancillaDecidableEq (p : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Ancilla p K) := inferInstance

abbrev Port (p : ℕ) (K I : Type) := BalancedKnownWordCandidate.Work (Ancilla p K) × I

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

noncomputable def program (a : ℚ) (p : ℕ) (seed : K) (P : Matrix I I ℂ)
    (L R V : Matrix (Bool × I) (Bool × I) ℂ) : List (AdjointStep (Port p K I)) :=
  let body := tensorProgram a p seed (ReflectionAbout P)
  BalancedKnownWordCandidate.word body L R V

noncomputable def query (p : ℕ) (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    Matrix (Port p K I) (Port p K I) ℂ :=
  BalancedKnownWordCandidate.queryWiring.apply
    (relabelGate (tensorEquiv p K I) (GuardedSkewPortCandidate.query p C))

def outputSeed (p : ℕ) (seed : K) : BalancedKnownWordCandidate.Work (Ancilla p K) :=
  BalancedKnownWordCandidate.seed (ancillaSeed p seed)

/-- The known contraction ports are charged input data here. Their production
and finite synthesis must be supplied separately; only the unknown drift source
is queried by this expanded word. -/
theorem balanced_input (a : ℚ) (ha : 0 < a) (ha1 : a ≤ 1) (p : ℕ)
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hAn : ‖A‖ ≤ (a : ℝ)/2)
    (hbias : ‖compress (encodingFiber seed) O (encodingFiber seed)-A‖ ≤
      (a : ℝ)*(1/2 : ℝ)^p/32)
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (hPA : P*A=A*P)
    (ρ t : ℝ) (hρ : 0 < ρ) (ht : t ≤ ρ^4) (haT : (a : ℝ)=4*t) (T S : Matrix I I ℂ)
    (L R V : Matrix (Bool × I) (Bool × I) ℂ)
    (hL : ProjectedUnitaryEncoding (ρ • T) L (encodingFiber false) (encodingFiber false))
    (hR : ProjectedUnitaryEncoding (ρ • S) R (encodingFiber false) (encodingFiber false))
    (hV : ProjectedUnitaryEncoding ((t/ρ^4) • (1 : Matrix I I ℂ)) V
      (encodingFiber false) (encodingFiber false)) :
    let N := GuardedSkewPortCandidate.actualBlock a p seed (ReflectionAbout P) O
    let B := T*((a : ℝ) • N)*S
    let W := program a p seed P L R V
    let Q := query p (controlOracle O)
    let F := encodingFiber (I := I) (outputSeed p seed)
    WellFormedAdjointCircuit W ∧ BlockEncoding B (evaluate Q W) F F (4*ρ^2) 0 ∧
      BlockEncoding (T*A*S) (evaluate Q W) F F (4*ρ^2) (4*ρ^2*((7/8 : ℝ)*(1/2)^p)) ∧
      adjointQueryCount W=108*loopDegree a⁻¹*totalDegree p ∧
      adjointGateCount W=(1026*loopDegree a⁻¹+216)*totalDegree p+334 ∧
      adjointQueryCount (adjointCircuit W)=108*loopDegree a⁻¹*totalDegree p ∧
      adjointGateCount (adjointCircuit W)=(1026*loopDegree a⁻¹+216)*totalDegree p+334 := by
  try dsimp only
  let N := GuardedSkewPortCandidate.actualBlock a p seed (ReflectionAbout P) O
  let body := tensorProgram a p seed (ReflectionAbout P)
  let Q₀ := relabelGate (tensorEquiv p K I) (GuardedSkewPortCandidate.query p (controlOracle O))
  have hc := GuardedDriftConsumerCandidate.actual_drift a ha ha1 p O hO seed A hA hAn hbias P hP hPA
  try dsimp only at hc
  have henc₀ := tensor_encoding p seed N _ hc.2.1
  have henc : ProjectedUnitaryEncoding N (evaluate Q₀ body)
      (encodingFiber (ancillaSeed p seed)) (encodingFiber (ancillaSeed p seed)) := by
    rw [show evaluate Q₀ body=_ from tensorProgram_evaluate a p seed (ReflectionAbout P) (controlOracle O)]
    exact henc₀
  have hb : WellFormedAdjointCircuit body :=
    (relabelWiring (tensorEquiv p K I)).word_wellFormed _ hc.1
  have hQ : Q₀ ∈ Matrix.unitaryGroup (Ancilla p K × I) ℂ := by
    apply relabelGate_mem_unitary
    change parallelOracle (J := Bool) (loweredQuery (S := Work p K) (controlOracle O)) ∈ _
    rw [loweredQuery_eq]
    exact parallelOracle_unitary (suppliedQuery_unitary _
      (controlOracle_unitary (parallelOracle_unitary hO)))
  have hf := BalancedKnownWordCandidate.word_consumer Q₀ hQ body hb N (ancillaSeed p seed) henc
    L R V (ρ • T) (ρ • S) (t/ρ^4) hL hR hV
  have he := hf.2.1
  have hscale : (4*ρ^2) • ((t/ρ^4) • (((ρ • T)*N)*(ρ • S)))=T*((a : ℝ) • N)*S := by
    rw [BalancedKnownWordCandidate.balanced_scale ρ t hρ.ne',← haT]
  have hBE : BlockEncoding (T*((a : ℝ) • N)*S)
      (evaluate (query p (controlOracle O)) (program a p seed P L R V))
      (encodingFiber (outputSeed p seed)) (encodingFiber (outputSeed p seed)) (4*ρ^2) 0 := by
    refine ⟨he.unitary,he.left_isometry,he.right_isometry,by positivity,le_rfl,?_⟩
    have hcorner : compress (encodingFiber (outputSeed p seed))
        (evaluate (query p (controlOracle O)) (program a p seed P L R V))
        (encodingFiber (outputSeed p seed))=(t/ρ^4) • (((ρ • T)*N)*(ρ • S)) := he.encoded
    rw [hcorner,hscale,sub_self,norm_zero]
  have hphysical : BlockEncoding (T*A*S)
      (evaluate (query p (controlOracle O)) (program a p seed P L R V))
      (encodingFiber (outputSeed p seed)) (encodingFiber (outputSeed p seed))
      (4*ρ^2) (4*ρ^2*((7/8 : ℝ)*(1/2)^p)) := by
    have hTn : ‖ρ • T‖ ≤ 1 := by
      rw [← hL.encoded]
      exact l2_norm_compress_le_one hL.left_isometry hL.unitary hL.right_isometry
    have hSn : ‖ρ • S‖ ≤ 1 := by
      rw [← hR.encoded]
      exact l2_norm_compress_le_one hR.left_isometry hR.unitary hR.right_isometry
    have herr := BalancedKnownWordCandidate.balanced_bias ρ (a : ℝ) ((7/8 : ℝ)*(1/2)^p)
      hρ (by rw [haT]; linarith only [ht]) (by positivity) T S ((a : ℝ) • N) A hTn hSn hc.2.2.2.2.1
    have hp := hBE.perturb (B := T*A*S) (by positivity : 0 ≤ 4*ρ^2*((7/8 : ℝ)*(1/2)^p))
      (by simpa only [norm_sub_rev] using! herr)
    simpa only [zero_add] using! hp
  have hcount := (relabelWiring (tensorEquiv p K I)).word_counts
    (GuardedSkewPortCandidate.program a p seed (ReflectionAbout P))
  have hq₀ : adjointQueryCount body=108*loopDegree a⁻¹*totalDegree p :=
    hcount.1.trans hc.2.2.2.2.2.2.1
  have hg₀ : adjointGateCount body=(1026*loopDegree a⁻¹+216)*totalDegree p+331 :=
    hcount.2.trans hc.2.2.2.2.2.2.2
  have hq : adjointQueryCount (program a p seed P L R V)=108*loopDegree a⁻¹*totalDegree p :=
    hf.2.2.1.trans hq₀
  have hg : adjointGateCount (program a p seed P L R V)=
      (1026*loopDegree a⁻¹+216)*totalDegree p+334 := by
    calc
      _ = adjointGateCount body+3 := hf.2.2.2.1
      _ = _ := by rw [hg₀]
  exact ⟨hf.1,hBE,hphysical,hq,hg,by simpa using! hq,by simpa using! hg⟩

#print axioms balanced_input
end Qatlib.BalancedGuardedInputCandidate
