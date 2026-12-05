import QatlibOpenQuestions.Concepts.ResolventCompiler.SkewSourceFront
import QatlibOpenQuestions.Concepts.ResolventCompiler.PrimitiveQueryWiring
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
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
OQ source-PR candidate. This proves the stated matrix-macro interface, with
supplied controlled source access and paid input accuracy. Known-gate synthesis
and the original pencil/CARE consumers retain their separate obligations.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
namespace Qatlib.SkewPrimitivePortCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open SkewPortTargetCandidate SkewSourceFrontCandidate PrimitiveQueryWiringCandidate
open MergedPrimitivePortCandidate GainCalibrationCandidate MergedPortBudgetCandidate
open CompletedSignalStabilityCandidate
open scoped Matrix.Norms.L2Operator

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype

abbrev SkewPort (p : ℕ) (K I : Type) := Port p K (Bool × I)

local instance portFintype (p : ℕ) (K I : Type) [Fintype K] [Fintype I] :
    Fintype (SkewPort p K I) := inferInstance
local instance portDecidableEq (p : ℕ) (K I : Type) [DecidableEq K] [DecidableEq I] :
    DecidableEq (SkewPort p K I) := inferInstance

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

noncomputable def program (γ : ℚ) (p : ℕ) (seed : K) : List (AdjointStep (SkewPort p K I)) :=
  substituteAdjointCircuit
    ((primitiveWiring (K := K) (I := Bool × I) p).word controlledWord)
    (primitiveProgram γ p seed (SkewPortTargetCandidate.finish (I := I)))

/-- Only public spectator lifts and reindexings of the originally supplied C O. -/
noncomputable def queryWiring (p : ℕ) : Wiring (Bool × (K × I)) (SkewPort p K I) :=
  (primitiveWiring (K := K) (I := Bool × I) p).comp liftControlWiring

noncomputable def query (p : ℕ) (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :=
  (queryWiring p).apply C

/-- The Bool × I column index is all logical input; only private work is initialized. -/
noncomputable def frame (p : ℕ) (seed : K) : Matrix (SkewPort p K I) (Bool × I) ℂ :=
  primitiveFrame p seed

theorem program_evaluate (γ : ℚ) (p : ℕ) (seed : K)
    (O : Matrix (K × I) (K × I) ℂ) :
    evaluate (query p (controlOracle O)) (program (I := I) γ p seed)=
      evaluate (primitiveQuery p (controlOracle (frontUnitary O)))
        (primitiveProgram γ p seed (SkewPortTargetCandidate.finish (I := I))) := by
  let w := primitiveWiring (K := K) (I := Bool × I) p
  let cs := primitiveProgram γ p seed (SkewPortTargetCandidate.finish (I := I))
  have hs := substitute_adjoint_evaluate_cost
    (w.apply (liftControl (controlOracle O))) (w.word controlledWord) cs
  have hb : evaluate (w.apply (liftControl (controlOracle O))) (w.word controlledWord)=
      primitiveQuery p (controlOracle (frontUnitary O)) := by
    rw [w.word_evaluate,controlledWord_evaluate]
    rfl
  exact hs.1.trans (congrArg (fun V => evaluate V cs) hb)

private theorem fee_identity (K d : ℕ) :
    (297*K+108)*d+161+(54*K*d)*2=(405*K+108)*d+161 := by ring

theorem skew_primitive_port (γ : ℚ) (hγ : 1 ≤ γ) (p : ℕ)
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hAn : ‖A‖ ≤ 1/2)
    (hbias : ‖(γ : ℝ) • compress (encodingFiber seed) O (encodingFiber seed)-A‖ ≤
      (1/2 : ℝ)^p/32) :
    WellFormedAdjointCircuit (program (I := I) γ p seed) ∧
      IsIsometry (frame (I := I) p seed) ∧
      ‖(evaluate (query p (controlOracle O)) (program (I := I) γ p seed)*frame (I := I) p seed-
        frame p seed*skewCompletion A : Matrix (SkewPort p K I) (Bool × I) ℂ)‖ ≤
          (7/8 : ℝ)*(1/2)^p ∧
      ‖(evaluate (query p (controlOracle O)) (adjointCircuit (program (I := I) γ p seed))*
        frame (I := I) p seed-frame p seed*(skewCompletion A)ᴴ :
          Matrix (SkewPort p K I) (Bool × I) ℂ)‖ ≤ (7/8 : ℝ)*(1/2)^p ∧
      adjointQueryCount (program (I := I) γ p seed)=54*loopDegree γ*totalDegree p ∧
      adjointGateCount (program (I := I) γ p seed)=(405*loopDegree γ+108)*totalDegree p+161 ∧
      adjointQueryCount (adjointCircuit (program (I := I) γ p seed))=54*loopDegree γ*totalDegree p ∧
      adjointGateCount (adjointCircuit (program (I := I) γ p seed))=
        (405*loopDegree γ+108)*totalDegree p+161 := by
  have hpaid : ‖(γ : ℝ) • compress (encodingFiber seed) (frontUnitary O) (encodingFiber seed)-
      generator A‖ ≤ (1/2 : ℝ)^p/32 := by
    rw [front_compress]
    exact (generator_bias _ _ _).trans hbias
  have hc := primitive_port γ hγ p (frontUnitary O) (frontUnitary_unitary O hO) seed
    (generator A) (generator_hermitian A hA) ((generator_norm A).trans hAn) hpaid
    (SkewPortTargetCandidate.finish (I := I))
    (tensorGate_unitary pauliX_unitary (Submonoid.one_mem _))
  let w := primitiveWiring (K := K) (I := Bool × I) p
  let cs := primitiveProgram γ p seed (SkewPortTargetCandidate.finish (I := I))
  have hs := substitute_adjoint_evaluate_cost
    (w.apply (liftControl (controlOracle O))) (w.word controlledWord) cs
  have hw : WellFormedAdjointCircuit (program (I := I) γ p seed) :=
    hs.2.2.2 (w.word_wellFormed controlledWord controlledWord_wellFormed) hc.1
  have hq : adjointQueryCount (program (I := I) γ p seed)=54*loopDegree γ*totalDegree p := by
    calc
      _ = adjointQueryCount cs*adjointQueryCount (w.word controlledWord) := hs.2.1
      _ = adjointQueryCount cs*1 := by rw [(w.word_counts controlledWord).1,controlledWord_counts.1]
      _ = _ := by rw [mul_one]; exact hc.2.2.2.2.1
  have hg : adjointGateCount (program (I := I) γ p seed)=
      (405*loopDegree γ+108)*totalDegree p+161 := by
    calc
      _ = adjointGateCount cs+adjointQueryCount cs*adjointGateCount (w.word controlledWord) := hs.2.2.1
      _ = adjointGateCount cs+adjointQueryCount cs*2 := by
        rw [(w.word_counts controlledWord).2,controlledWord_counts.2]
      _ = (297*loopDegree γ+108)*totalDegree p+161+(54*loopDegree γ*totalDegree p)*2 := by
        rw [show adjointGateCount cs=_ from hc.2.2.2.2.2.1,
          show adjointQueryCount cs=_ from hc.2.2.2.2.1]
      _ = _ := fee_identity _ _
  have hf : ‖(evaluate (query p (controlOracle O)) (program (I := I) γ p seed)*frame (I := I) p seed-
      frame p seed*skewCompletion A : Matrix (SkewPort p K I) (Bool × I) ℂ)‖ ≤
        (7/8 : ℝ)*(1/2)^p := by
    rw [program_evaluate,← finish_completed A hA hAn]
    exact hc.2.2.1
  have hquery : query p (controlOracle O) ∈ Matrix.unitaryGroup (SkewPort p K I) ℂ :=
    (queryWiring p).unitary _ (controlOracle_unitary hO)
  have hi := InitializedAdjointCandidate.adjoint_frame_error _ (skewCompletion A)
    (frame (I := I) p seed) (hw.evaluate_unitary hquery) (skewCompletion_unitary A hA hAn)
    ((7/8 : ℝ)*(1/2)^p) hf
  rw [← evaluate_adjointCircuit] at hi
  exact ⟨hw,hc.2.1,hf,hi,hq,hg,by simpa using! hq,by simpa using! hg⟩

#print axioms program_evaluate
#print axioms skew_primitive_port
end Qatlib.SkewPrimitivePortCandidate
