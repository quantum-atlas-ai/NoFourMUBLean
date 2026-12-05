module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalAttenuation
public import Qatlib.Concepts.QspSimulation.Achievability.OraclePerturbation

@[expose] public section

open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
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
/-!
Generic candidate retained in this OQ source PR. The finite attenuation data
are computed by rational comparisons; real trigonometric constants appear only
in the correctness proof. This proves matrix-macro semantics and costs, not a
compiler to a universal elementary gate set or the original CARE pipeline.
-/
set_option autoImplicit false
namespace Qatlib.FiniteScaleEightCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral RationalAttenuationCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def liftWord (D : Matrix Bool Bool ℂ) (cs : List (AdjointStep H)) :
    List (AdjointStep (Bool × H)) :=
  cs.map scaleEightLiftStep ++ [.gate (TensorGate D (1 : Matrix H H ℂ))]

private theorem mapped_evaluate (O : Matrix H H ℂ) (cs : List (AdjointStep H)) :
    evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) (cs.map scaleEightLiftStep) =
      TensorGate (1 : Matrix Bool Bool ℂ) (evaluate O cs) := by
  induction cs with
  | nil => simp [evaluate, tensorGate_one]
  | cons c cs ih =>
    cases c <;> simp [List.map_cons, scaleEightLiftStep, evaluate, instructionMatrix, ih,
      tensorGate_conjTranspose, tensorGate_mul]

private theorem mapped_wellFormed (cs : List (AdjointStep H)) (hcs : WellFormedAdjointCircuit cs) :
    WellFormedAdjointCircuit (cs.map scaleEightLiftStep) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    cases c <;> simp only [List.map_cons, scaleEightLiftStep,
      WellFormedAdjointCircuit.gate_cons_iff, WellFormedAdjointCircuit.forward_cons_iff,
      WellFormedAdjointCircuit.backward_cons_iff] at hcs ⊢
    · exact ⟨tensorGate_unitary (Submonoid.one_mem _) hcs.1, ih hcs.2⟩
    · exact ih hcs
    · exact ih hcs

theorem liftWord_properties (D : Matrix Bool Bool ℂ) (hD : D ∈ Matrix.unitaryGroup Bool ℂ)
    (O : Matrix H H ℂ) (cs : List (AdjointStep H)) (hcs : WellFormedAdjointCircuit cs) :
    WellFormedAdjointCircuit (liftWord D cs) ∧
      evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) (liftWord D cs) =
        TensorGate D (evaluate O cs) ∧
      adjointQueryCount (liftWord D cs) = adjointQueryCount cs ∧
      adjointGateCount (liftWord D cs) = adjointGateCount cs+1 := by
  have hm : adjointQueryCount (cs.map scaleEightLiftStep) = adjointQueryCount cs ∧
      adjointGateCount (cs.map scaleEightLiftStep) = adjointGateCount cs := by
    clear hcs
    induction cs with
    | nil => exact ⟨rfl,rfl⟩
    | cons c cs ih => cases c <;> simp [scaleEightLiftStep,adjointQueryCount,adjointGateCount,ih]
  refine ⟨(mapped_wellFormed cs hcs).append ?_, ?_, ?_, ?_⟩
  · simpa only [WellFormedAdjointCircuit.gate_cons_iff,WellFormedAdjointCircuit.nil,and_true] using
      tensorGate_unitary hD (Submonoid.one_mem (Matrix.unitaryGroup H ℂ))
  · rw [liftWord,evaluate_append,mapped_evaluate]
    simp [evaluate,instructionMatrix,tensorGate_mul]
  · simp [liftWord,adjointQueryCount_append,adjointQueryCount,hm.1]
  · simp [liftWord,adjointGateCount_append,adjointGateCount,hm.2]

/-- A parameterized form of Frozen's private level ledger, using its public
actual OAA expansion theorem rather than a new amplification word. -/
theorem levels_properties (R : Matrix H I ℂ) (hR : IsIsometry R)
    (cs : List (AdjointStep H)) (hcs : WellFormedAdjointCircuit cs) (n : ℕ) :
    WellFormedAdjointCircuit (scaleEightLevels R n cs) ∧
      adjointQueryCount (scaleEightLevels R n cs) = 3^n*adjointQueryCount cs ∧
      adjointGateCount (scaleEightLevels R n cs)+2 = 3^n*(adjointGateCount cs+2) := by
  induction n with
  | zero => simp [scaleEightLevels,hcs]
  | succ n ih =>
    have h := coherent_oaa_expanded_subroutine (1 : Matrix H H ℂ)
      (scaleEightLevels R n cs) R ih.1 hR
    refine ⟨h.2.2.2,?_,?_⟩
    · rw [scaleEightLevels,h.2.1,ih.2.1,pow_succ]
      ring
    · rw [scaleEightLevels,h.2.2.1,pow_succ]
      nlinarith [ih.2.2]

theorem levels_error (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (R : Matrix H I ℂ) (hR : IsIsometry R)
    (cs ds : List (AdjointStep H)) (hcs : WellFormedAdjointCircuit cs)
    (hds : WellFormedAdjointCircuit ds) (d : ℝ) (hd : 0 ≤ d)
    (herr : ‖evaluate O cs-evaluate O ds‖ ≤ d) (n : ℕ) :
    ‖evaluate O (scaleEightLevels R n cs)-evaluate O (scaleEightLevels R n ds)‖ ≤
      (3 : ℝ)^n*d := by
  have hw := coherent_oaa_word_correct (1 : Matrix H H ℂ) R hR (Submonoid.one_mem _)
  induction n with
  | zero => simpa [scaleEightLevels] using herr
  | succ n ih =>
    have hs := levels_properties R hR cs hcs n
    have ht := levels_properties R hR ds hds n
    have e1 := substitute_adjoint_evaluate_cost O (scaleEightLevels R n cs) (coherentOAAWord R)
    have e2 := substitute_adjoint_evaluate_cost O (scaleEightLevels R n ds) (coherentOAAWord R)
    simp only [scaleEightLevels, e1.1, e2.1]
    have h := evaluate_operator_error_le_queries (coherentOAAWord R)
      (evaluate O (scaleEightLevels R n ds)) (evaluate O (scaleEightLevels R n cs))
      ((3 : ℝ)^n*d) hw.1 (ht.1.evaluate_unitary hO) (hs.1.evaluate_unitary hO)
      (by positivity) ih
    rw [hw.2.1] at h
    convert h using 1
    push_cast
    rw [pow_succ]
    ring

noncomputable def finiteAmplify (R : Matrix H I ℂ) (cs : List (AdjointStep H)) (b k : ℕ) :
    List (AdjointStep (Bool × H)) :=
  scaleEightLevels (scaleEightFrame R) 3 (liftWord (finiteAttenuation b k) cs)

theorem finiteAmplify_properties (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (R : Matrix H I ℂ) (hR : IsIsometry R) (cs : List (AdjointStep H))
    (hcs : WellFormedAdjointCircuit cs) (b k : ℕ) :
    WellFormedAdjointCircuit (finiteAmplify R cs b k) ∧
      adjointQueryCount (finiteAmplify R cs b k) = 27*adjointQueryCount cs ∧
      adjointGateCount (finiteAmplify R cs b k) = 27*adjointGateCount cs+79 ∧
      ‖evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) (finiteAmplify R cs b k)-
        evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) (scaleEightAmplifyWord R cs)‖ ≤
          27*(32/2^k+1/(4*2^b)) := by
  have hf := liftWord_properties (finiteAttenuation b k) (finiteAttenuation_unitary b k) O cs hcs
  have hx := scale_eight_lift_frame_and_body H I O R cs hR hcs
  have hV := tensorGate_unitary (Submonoid.one_mem (Matrix.unitaryGroup Bool ℂ)) hO
  have herr : ‖evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) (liftWord (finiteAttenuation b k) cs)-
      evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) (scaleEightLiftWord cs)‖ ≤
      32/2^k+1/(4*2^b) := by
    rw [hf.2.1,hx.2.2,tensorGate_sub_left,l2_norm_tensorGate]
    exact (mul_le_mul (finiteAttenuation_error b k) (l2_norm_unitary_le_one (hcs.evaluate_unitary hO))
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hl := levels_properties (scaleEightFrame R) hx.1
    (liftWord (finiteAttenuation b k) cs) hf.1 3
  have he := levels_error _ hV (scaleEightFrame R) hx.1
    (liftWord (finiteAttenuation b k) cs) (scaleEightLiftWord cs) hf.1 hx.2.1
    _ (by positivity) herr 3
  refine ⟨hl.1,?_,?_,?_⟩
  · simpa only [hf.2.2.1,show (3 : ℕ)^3=27 by norm_num,finiteAmplify] using hl.2.1
  · have hh := hl.2.2
    rw [hf.2.2.2] at hh
    change adjointGateCount (finiteAmplify R cs b k)+2 = 3^3*(adjointGateCount cs+1+2) at hh
    omega
  · simpa only [show (3 : ℝ)^3=27 by norm_num,finiteAmplify,scaleEightAmplifyWord] using he

end Qatlib.FiniteScaleEightCandidate
