import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedSkewPort
import QatlibOpenQuestions.Concepts.ResolventCompiler.ProjectorGuardFacts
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
namespace Qatlib.GuardedDriftConsumerCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation GuardedSkewPortCandidate ProjectorGuardFactsCandidate
open SkewQueryLayoutCandidate NormalizedSkewPortCandidate
open GainCalibrationCandidate MergedPortBudgetCandidate
open scoped Matrix.Norms.L2Operator

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype
local instance workDecidableEq (p : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Work p K) := inferInstance

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- The actual fixed drift is skew and active-split preserving before balancing.
Its physical-target bias is paid once; this does not replace later CARE proofs. -/
theorem actual_drift (a : ℚ) (ha : 0 < a) (ha1 : a ≤ 1) (p : ℕ)
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hAn : ‖A‖ ≤ (a : ℝ)/2)
    (hbias : ‖compress (encodingFiber seed) O (encodingFiber seed)-A‖ ≤
      (a : ℝ)*(1/2 : ℝ)^p/32)
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (hPA : P*A=A*P) :
    let Z := ReflectionAbout P
    let N := actualBlock a p seed Z O
    let Atilde := (a : ℝ) • N
    let W := program a p seed Z
    let Q := query (I := I) p (controlOracle O)
    let F := frame (I := I) p seed
    WellFormedAdjointCircuit W ∧ ProjectedUnitaryEncoding N (evaluate Q W) F F ∧
      Atildeᴴ= -Atilde ∧ P*Atilde=Atilde*P ∧
      ‖Atilde-A‖ ≤ (a : ℝ)*((7/8 : ℝ)*(1/2)^p) ∧
      BlockEncoding A (evaluate Q W) F F (a : ℝ) ((a : ℝ)*((7/8 : ℝ)*(1/2)^p)) ∧
      adjointQueryCount W=108*loopDegree a⁻¹*totalDegree p ∧
      adjointGateCount W=(1026*loopDegree a⁻¹+216)*totalDegree p+331 := by
  try dsimp only
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have h := guarded_skew_port a ha ha1 p O hO seed A hA hAn hbias (ReflectionAbout P)
    (reflectionAbout_unitary hP) (reflectionAbout_conjTranspose hP) (reflection_invariant P A hP hPA)
  try dsimp only at h
  have hskew : ((a : ℝ) • actualBlock a p seed (ReflectionAbout P) O)ᴴ=
      -((a : ℝ) • actualBlock a p seed (ReflectionAbout P) O) := by
    simp only [Matrix.conjTranspose_smul,star_trivial,h.2.2.1,smul_neg]
  have hsplit : P*((a : ℝ) • actualBlock a p seed (ReflectionAbout P) O)=
      ((a : ℝ) • actualBlock a p seed (ReflectionAbout P) O)*P := by
    rw [Matrix.mul_smul,Matrix.smul_mul,commute_of_reflection P _ h.2.2.2.1]
  have he := rescale_error (a : ℝ) haR _ A ((7/8 : ℝ)*(1/2)^p) h.2.2.2.2.1
  have hp : BlockEncoding A (evaluate (query p (controlOracle O)) (program a p seed (ReflectionAbout P)))
      (frame (I := I) p seed) (frame p seed) (a : ℝ) ((a : ℝ)*((7/8 : ℝ)*(1/2)^p)) := by
    refine ⟨h.2.1.unitary,h.2.1.left_isometry,h.2.1.right_isometry,haR,by positivity,?_⟩
    rw [h.2.1.encoded]
    simpa only [norm_sub_rev] using! he
  exact ⟨h.1,h.2.1,hskew,hsplit,he,hp,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩

#print axioms actual_drift
end Qatlib.GuardedDriftConsumerCandidate
