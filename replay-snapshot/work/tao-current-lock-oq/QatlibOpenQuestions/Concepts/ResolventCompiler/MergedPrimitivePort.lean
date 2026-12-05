import QatlibOpenQuestions.Concepts.ResolventCompiler.CalibratedSourceConsumer
import QatlibOpenQuestions.Concepts.ResolventCompiler.MergedPhysicalPort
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
Generic OQ source-PR candidate. The unknown input is the original supplied
controlled raw source. Public finite data, full dirty-work semantics and
literal adjoints are retained. This matrix-macro port does not supply the
upstream physical-bias evidence, elementary synthesis or original-unit proof.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
namespace Qatlib.MergedPrimitivePortCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate ControlledSourceLoweringCandidate
open SymmetrizedSourceWiringCandidate DirectExpandedSourceCandidate
open GainCalibrationCandidate CalibratedSourceConsumerCandidate CalibratedSourceLayoutCandidate
open MergedLCUTableCandidate MergedPortBudgetCandidate MergedRationalBodyCandidate
open FiniteInverseCorrectionCandidate FiniteScaleEightCandidate RationalPrefixCandidate
open CompletedSignalStabilityCandidate
open scoped Matrix.Norms.L2Operator

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype

abbrev Label (p : ℕ) := Labels (totalDegree p+2)
abbrev Port (p : ℕ) (K I : Type) :=
  Extended (Payload (MergedFinitePortCandidate.anchor p) (Label p) (Bool × K) I)

local instance portFintype (p : ℕ) (K I : Type) [Fintype K] [Fintype I] :
    Fintype (Port p K I) := inferInstance
local instance portDecidableEq (p : ℕ) (K I : Type) [DecidableEq K] [DecidableEq I] :
    DecidableEq (Port p K I) := inferInstance

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

noncomputable def suffixWithData (p : ℕ) (seed : K) (S : Matrix I I ℂ)
    (data : TableData (totalDegree p)) :
    List (AdjointStep (Whole (totalDegree p) (Label p) (Bool × K) I)) :=
  let a := MergedFinitePortCandidate.anchor p
  let W := rationalPowerWord (K := Bool × (Bool × K)) (I := I) a
    (powerDegree (totalDegree p)) (MergedLCUTableCandidate.phase (totalDegree p)) (weight data) (precision p)
  let R := MergedFinitePortCandidate.baseFrame (I := I) p (false,(false,seed))
  AdjointStep.gate (MergedFinitePortCandidate.finish p S) :: finiteAmplify R W (precision p+6) (precision p)

/-- A single actual table packet supplies both the inner finite attenuation
pair and all outer finite coefficient weights. No physical target is an input. -/
noncomputable def primitiveProgram (γ : ℚ) (p : ℕ) (seed : K) (S : Matrix I I ℂ) :
    List (AdjointStep (Port p K I)) :=
  let data := tableData γ (correctionOrder p) (sqrtOrder p)
  let body := CalibratedSourceLayoutCandidate.body (I := I) γ data.calibration seed
  fullWord (MergedFinitePortCandidate.anchor p) (Label p) (Bool × K) I body (suffixWithData p seed S data)

noncomputable def primitiveQuery (p : ℕ)
    (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    Matrix (Port p K I) (Port p K I) ℂ :=
  physicalQuery (MergedFinitePortCandidate.anchor p) (Label p) (Bool × K) I
    (NativeAmplifiedBodyCandidate.rawControlLift C)

noncomputable def primitiveFrame (p : ℕ) (seed : K) : Matrix (Port p K I) I ℂ :=
  zeroFrame (Payload (MergedFinitePortCandidate.anchor p) (Label p) (Bool × K) I)*
    (coordinateFrame (portEquiv (MergedFinitePortCandidate.anchor p) (Label p) (Bool × K) I).symm*
      MergedFinitePortCandidate.frame (I := I) p (false,(false,seed)))

theorem primitiveProgram_eq (γ : ℚ) (p : ℕ) (seed : K) (S : Matrix I I ℂ) :
    primitiveProgram γ p seed S=
      fullWord (MergedFinitePortCandidate.anchor p) (Label p) (Bool × K) I
        (CalibratedSourceLayoutCandidate.body (I := I) γ (calibrationData γ).1 seed)
        (MergedFinitePortCandidate.program γ p (false,(false,seed)) S) := by
  dsimp only [primitiveProgram,suffixWithData,MergedFinitePortCandidate.program,mergedWord]
  rw [(table_calibration γ (correctionOrder p) (sqrtOrder p)).1]
  rfl

private theorem body_gate_offset (K g : ℕ) (hK : 81 ≤ K) (hg : g=7*K-2) : g+2=7*K := by omega

private theorem fee_identity (K d g : ℕ) (hg : g+2=7*K) :
    162*d+161+27*d*(g+2*(2*K))=(297*K+108)*d+161 := by
  have hs := congrArg (fun n : ℕ => 27*d*n) hg
  try dsimp only at hs
  nlinarith only [hs]

theorem primitive_port (γ : ℚ) (hγ : 1 ≤ γ) (p : ℕ)
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (hHn : ‖H‖ ≤ 1/2)
    (hbias : ‖(γ : ℝ) • compress (encodingFiber seed) O (encodingFiber seed)-H‖ ≤
      (1/2 : ℝ)^p/32)
    (S : Matrix I I ℂ) (hS : S ∈ Matrix.unitaryGroup I ℂ) :
    WellFormedAdjointCircuit (primitiveProgram γ p seed S) ∧
      IsIsometry (primitiveFrame (I := I) p seed) ∧
      ‖(evaluate (primitiveQuery p (controlOracle O)) (primitiveProgram γ p seed S)*
        primitiveFrame (I := I) p seed-primitiveFrame p seed*(S*completed H) : Matrix (Port p K I) I ℂ)‖ ≤
          (7/8 : ℝ)*(1/2)^p ∧
      ‖(evaluate (primitiveQuery p (controlOracle O)) (adjointCircuit (primitiveProgram γ p seed S))*
        primitiveFrame (I := I) p seed-primitiveFrame p seed*((completed H)ᴴ*Sᴴ) : Matrix (Port p K I) I ℂ)‖ ≤
          (7/8 : ℝ)*(1/2)^p ∧
      adjointQueryCount (primitiveProgram γ p seed S)=54*loopDegree γ*totalDegree p ∧
      adjointGateCount (primitiveProgram γ p seed S)=(297*loopDegree γ+108)*totalDegree p+161 ∧
      adjointQueryCount (adjointCircuit (primitiveProgram γ p seed S))=54*loopDegree γ*totalDegree p ∧
      adjointGateCount (adjointCircuit (primitiveProgram γ p seed S))=
        (297*loopDegree γ+108)*totalDegree p+161 := by
  let body := CalibratedSourceLayoutCandidate.body (I := I) γ (calibrationData γ).1 seed
  let U := source γ (calibrationData γ).1 seed O
  let B := actualBlock γ O (encodingFiber seed)
  let cs := MergedFinitePortCandidate.program γ p (false,(false,seed)) S
  let F := MergedFinitePortCandidate.frame (I := I) p (false,(false,seed))
  let T := S*completed H
  have hb := actual_source_consumer γ hγ p O hO seed H hH hHn hbias
  try dsimp only at hb
  have hf := MergedPhysicalPortCandidate.physical_port γ hγ p B H U (false,(false,seed))
    hb.2.1 hb.2.2.1 hH hHn hb.2.2.2.2.1 S hS
  have hT : T ∈ Matrix.unitaryGroup I ℂ :=
    (Matrix.unitaryGroup I ℂ).mul_mem hS
      (CompletedSignalCandidate.completed_signal_unitary I H hH (hHn.trans (by norm_num)))
  have h := fullWord_consumer (MergedFinitePortCandidate.anchor p) (Label p) (Bool × K) I
    (NativeAmplifiedBodyCandidate.rawLift O) (rawLift_unitary O hO) body hb.1 cs hf.1 F
    (MergedFinitePortCandidate.frame_isometry p (false,(false,seed))) T hT ((7/8 : ℝ)*(1/2)^p) hf.2.1
  try dsimp only at h
  have hquery : primitiveQuery p (controlOracle O)=
      physicalQuery (MergedFinitePortCandidate.anchor p) (Label p) (Bool × K) I
        (controlOracle (NativeAmplifiedBodyCandidate.rawLift O)) := by
    rw [primitiveQuery,NativeAmplifiedBodyCandidate.rawControlLift_eq]
  rw [← primitiveProgram_eq γ p seed S] at h
  rw [← hquery] at h
  have hqb : adjointQueryCount body=2*loopDegree γ := hb.2.2.2.2.2.1
  have hgb : adjointGateCount body=7*loopDegree γ-2 := hb.2.2.2.2.2.2
  have hqc : adjointQueryCount cs=27*totalDegree p := hf.2.2.2.1
  have hgc : adjointGateCount cs=162*totalDegree p+161 := hf.2.2.2.2.1
  have hq : adjointQueryCount (primitiveProgram γ p seed S)=54*loopDegree γ*totalDegree p := by
    rw [h.2.2.2.2.1,hqb,hqc]
    ring
  have hg : adjointGateCount (primitiveProgram γ p seed S)=
      (297*loopDegree γ+108)*totalDegree p+161 := by
    rw [h.2.2.2.2.2.1,hqb,hqc,hgc]
    exact fee_identity _ _ _ (body_gate_offset _ _ (loop_bounds γ hγ).1 hgb)
  have hi : ‖(evaluate (primitiveQuery p (controlOracle O))
      (adjointCircuit (primitiveProgram γ p seed S))*primitiveFrame (I := I) p seed-
      primitiveFrame p seed*((completed H)ᴴ*Sᴴ) : Matrix (Port p K I) I ℂ)‖ ≤
      (7/8 : ℝ)*(1/2)^p := by
    simpa only [T,Matrix.conjTranspose_mul] using! h.2.2.2.1
  exact ⟨h.1,h.2.1,h.2.2.1,hi,hq,hg,by simpa using! hq,by simpa using! hg⟩

theorem primitive_query_formula_bound (γ : ℚ) (hγ : 1 ≤ γ) (p : ℕ) :
    ((54*loopDegree γ*totalDegree p : ℕ) : ℚ) < 10368*γ*(totalDegree p : ℚ) := by
  have hD : (0 : ℚ) < totalDegree p := by
    exact_mod_cast (show 0 < totalDegree p by rw [totalDegree_formula]; positivity)
  have hm := mul_lt_mul_of_pos_right (loop_bounds γ hγ).2.2 hD
  calc
    _ = 54*((loopDegree γ : ℚ)*(totalDegree p : ℚ)) := by push_cast; ring
    _ < 54*(192*γ*(totalDegree p : ℚ)) := mul_lt_mul_of_pos_left hm (by norm_num)
    _ = _ := by ring

theorem primitive_query_quadratic_bound (γ : ℚ) (hγ : 1 ≤ γ) (p : ℕ) :
    ((54*loopDegree γ*totalDegree p : ℕ) : ℚ) < 42467328*γ*((p+1 : ℕ) : ℚ)^2 := by
  have hD : (totalDegree p : ℚ) ≤ 4096*((p+1 : ℕ) : ℚ)^2 := by
    exact_mod_cast (show totalDegree p ≤ 4096*(p+1)^2 by have hh := label_quadratic p; omega)
  apply (primitive_query_formula_bound γ hγ p).trans_le
  calc
    _ ≤ 10368*γ*(4096*((p+1 : ℕ) : ℚ)^2) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by ring

#print axioms primitive_port
#print axioms primitive_query_quadratic_bound
end Qatlib.MergedPrimitivePortCandidate
