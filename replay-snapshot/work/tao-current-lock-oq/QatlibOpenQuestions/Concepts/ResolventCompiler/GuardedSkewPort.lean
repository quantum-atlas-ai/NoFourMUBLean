import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedSourceCompiler
import QatlibOpenQuestions.Concepts.ResolventCompiler.SkewQueryLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.NormalizedSkewPort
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
OQ source-PR candidate: actual matrix-macro words retain the original supplied
controlled-source interface and all work. Public frame/guard production,
known-gate synthesis and later CARE consumers are separate obligations.
-/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 8192
namespace Qatlib.GuardedSkewPortCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open ActualSkewPinchCandidate SpectatorQueryLayoutCandidate GuardedSourceCompilerCandidate
open SkewQueryLayoutCandidate NormalizedSkewPortCandidate ControlledSourceLoweringCandidate
open GainCalibrationCandidate MergedPortBudgetCandidate
open scoped Matrix.Norms.L2Operator

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype

abbrev Port (p : ℕ) (K I : Type) := Bool × Extended (Work p K × (K × I))

local instance workDecidableEq (p : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Work p K) := inferInstance

local instance portFintype (p : ℕ) (K I : Type) [Fintype K] [Fintype I] :
    Fintype (Port p K I) := inferInstance
local instance portDecidableEq (p : ℕ) (K I : Type) [DecidableEq K] [DecidableEq I] :
    DecidableEq (Port p K I) := inferInstance

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

noncomputable def inputFrame (p : ℕ) (seed : K) :
    Matrix (SkewPrimitivePortCandidate.SkewPort p K I) I ℂ :=
  SkewPrimitivePortCandidate.frame p seed*encodingFiber false

/-- Bind the original finite program once. The known guard uses only the public
frame and Z, with identity on its complement; source/target matrices are absent. -/
noncomputable def program (a : ℚ) (p : ℕ) (seed : K) (Z : Matrix I I ℂ) :
    List (AdjointStep (Port p K I)) :=
  let body := SkewPrimitivePortCandidate.program (I := I) a⁻¹ p seed
  let F := inputFrame (I := I) p seed
  guardedWord (sourceEquiv p K I) body F Z

noncomputable def query (p : ℕ) (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    Matrix (Port p K I) (Port p K I) ℂ := guardedQuery (S := Work p K) C

noncomputable def frame (p : ℕ) (seed : K) : Matrix (Port p K I) I ℂ :=
  guardedFrame (sourceEquiv p K I) (inputFrame p seed)

noncomputable def actualBlock (a : ℚ) (p : ℕ) (seed : K) (Z : Matrix I I ℂ)
    (O : Matrix (K × I) (K × I) ℂ) : Matrix I I ℂ :=
  pinch Z (skewPart (compress (inputFrame p seed)
    (evaluate (SkewPrimitivePortCandidate.query p (controlOracle O))
      (SkewPrimitivePortCandidate.program (I := I) a⁻¹ p seed)) (inputFrame p seed)))

private theorem fee_identity (K d : ℕ) :
    2*((405*K+108)*d+161)+4*(54*K*d)+9=(1026*K+216)*d+331 := by ring

theorem guarded_skew_port (a : ℚ) (ha : 0 < a) (ha1 : a ≤ 1) (p : ℕ)
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hAn : ‖A‖ ≤ (a : ℝ)/2)
    (hbias : ‖compress (encodingFiber seed) O (encodingFiber seed)-A‖ ≤
      (a : ℝ)*(1/2 : ℝ)^p/32)
    (Z : Matrix I I ℂ) (hZ : Z ∈ Matrix.unitaryGroup I ℂ) (hZa : Zᴴ=Z)
    (hAZ : Zᴴ*A*Z=A) :
    let N := actualBlock a p seed Z O
    let W := program a p seed Z
    let Q := query p (controlOracle O)
    let F := frame (I := I) p seed
    WellFormedAdjointCircuit W ∧ ProjectedUnitaryEncoding N (evaluate Q W) F F ∧
      Nᴴ= -N ∧ Z*N=N*Z ∧ ‖N-normalized a A‖ ≤ (7/8 : ℝ)*(1/2)^p ∧ ‖N‖ ≤ 1 ∧
      adjointQueryCount W=108*loopDegree a⁻¹*totalDegree p ∧
      adjointGateCount W=(1026*loopDegree a⁻¹+216)*totalDegree p+331 ∧
      adjointQueryCount (adjointCircuit W)=108*loopDegree a⁻¹*totalDegree p ∧
      adjointGateCount (adjointCircuit W)=(1026*loopDegree a⁻¹+216)*totalDegree p+331 := by
  try dsimp only
  let body := SkewPrimitivePortCandidate.program (I := I) a⁻¹ p seed
  let F := inputFrame (I := I) p seed
  have hc := normalized_skew_port a ha ha1 p O hO seed A hA hAn hbias
  have henc := hc.2.2.2.2.1
  have hz : Zᴴ*normalized a A*Z=normalized a A := by
    simp only [normalized,Matrix.mul_smul,Matrix.smul_mul,hAZ]
  have he : ‖compress F (evaluate ((layout (sourceEquiv p K I)).apply (controlOracle O)) body) F-
      normalized a A‖ ≤ (7/8 : ℝ)*(1/2)^p := by
    rw [source_apply]
    simpa only [one_smul,norm_sub_rev] using! henc.error_le
  have hg := guarded_consumer (sourceEquiv p K I) O hO body hc.1 F henc.left_isometry
    Z hZ hZa (normalized a A) (normalized_skew a A hA) hz ((7/8 : ℝ)*(1/2)^p) he
  try dsimp only at hg
  rw [source_apply] at hg
  have hq : adjointQueryCount (program a p seed Z)=108*loopDegree a⁻¹*totalDegree p := by
    calc
      _ = 2*adjointQueryCount body := hg.2.2.2.2.2.2.1
      _ = _ := by rw [show adjointQueryCount body=_ from hc.2.2.2.2.2.1]; ring
  have hfee : adjointGateCount (program a p seed Z)=(1026*loopDegree a⁻¹+216)*totalDegree p+331 := by
    calc
      _ = 2*adjointGateCount body+4*adjointQueryCount body+9 := hg.2.2.2.2.2.2.2
      _ = 2*((405*loopDegree a⁻¹+108)*totalDegree p+161)+4*(54*loopDegree a⁻¹*totalDegree p)+9 := by
        rw [show adjointGateCount body=_ from hc.2.2.2.2.2.2,
          show adjointQueryCount body=_ from hc.2.2.2.2.2.1]
      _ = _ := fee_identity _ _
  exact ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2.1,hg.2.2.2.2.2.1,
    hq,hfee,by simpa using! hq,by simpa using! hfee⟩

#print axioms guarded_skew_port
end Qatlib.GuardedSkewPortCandidate
