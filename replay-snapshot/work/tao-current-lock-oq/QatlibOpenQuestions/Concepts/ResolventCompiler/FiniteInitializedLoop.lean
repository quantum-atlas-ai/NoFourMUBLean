module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.PubliclyInitializedInstrument
public import Qatlib.Concepts.MixedInstrument.ClockBridge.UnboundedInstrumentLoop

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdaptiveQuery.RawProcess
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.MixedInstrument.ClockBridge
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

/-! OQ local candidate. The finite first-success quantum instrument
uses the actual reset-before-attempt maps. Its false outcome means
exhaustion; the successful conditional density is the single-attempt
density, rather than a state that accumulates error with the fuel. -/
set_option autoImplicit false
namespace Qatlib.FiniteInitializedLoopCandidate
open Matrix
open scoped ComplexOrder

variable {N D : ℕ}

noncomputable irreducible_def instrument (I : Instrument Bool D D) (fuel : ℕ) : Instrument Bool D D :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches (fun b => if b then loopPartialMap I fuel else loopContinueMap I fuel)
    (by intro b; cases b
        · exact loopContinueMap_completelyPositive I fuel
        · exact loopPartialMap_completelyPositive I fuel)
    (by intro X
        simp only [Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,Matrix.trace_add]
        exact loop_trace_partition I fuel X)

theorem branch_true (I : Instrument Bool D D) (fuel : ℕ) (X : Operator D) :
    (instrument I fuel).branch true X=loopPartialMap I fuel X := by
  rw [instrument_def]
  rfl

theorem branch_false (I : Instrument Bool D D) (fuel : ℕ) (X : Operator D) :
    (instrument I fuel).branch false X=loopContinueMap I fuel X := by
  rw [instrument_def]
  rfl

theorem continue_trace (I : Instrument Bool N D) (j : Fin N) (fuel : ℕ) (X : Operator D) :
    Matrix.trace (loopContinueMap (PubliclyInitializedInstrumentCandidate.instrument I j) fuel X)=
      Matrix.trace X*(Matrix.trace (I.branch false (outerProduct (Ket j))))^fuel := by
  induction fuel with
  | zero => simp
  | succ fuel ih =>
    rw [loopContinueMap_succ_apply,PubliclyInitializedInstrumentCandidate.branch,Matrix.trace_smul,smul_eq_mul,ih,pow_succ]
    ring

theorem success_branch (I : Instrument Bool N D) (j : Fin N) (fuel : ℕ) (X : Operator D)
    (hX : IsDensityOperator X) :
    (instrument (PubliclyInitializedInstrumentCandidate.instrument I j) fuel).branch true X=
      ((∑ k ∈ Finset.range fuel, (instrumentProb I (outerProduct (Ket j)) false)^k : ℝ) : ℂ) •
        I.branch true (outerProduct (Ket j)) := by
  rw [branch_true,loopPartialMap_apply]
  simp_rw [loopHaltAt_apply,PubliclyInitializedInstrumentCandidate.branch,continue_trace,hX.2,one_mul,
    trace_branch_eq I (outerProduct_posSemidef _) false,← Complex.ofReal_pow]
  rw [← Finset.sum_smul,← Complex.ofReal_sum]

theorem failure_probability (I : Instrument Bool N D) (j : Fin N) (fuel : ℕ) (X : Operator D)
    (hX : IsDensityOperator X) :
    instrumentProb (instrument (PubliclyInitializedInstrumentCandidate.instrument I j) fuel) X false=
      (instrumentProb I (outerProduct (Ket j)) false)^fuel := by
  rw [instrumentProb,branch_false,continue_trace,hX.2,one_mul,
    trace_branch_eq I (outerProduct_posSemidef _) false,← Complex.ofReal_pow,Complex.ofReal_re]

theorem success_probability (I : Instrument Bool N D) (j : Fin N) (fuel : ℕ) (X : Operator D)
    (hX : IsDensityOperator X) :
    instrumentProb (instrument (PubliclyInitializedInstrumentCandidate.instrument I j) fuel) X true=
      1-(instrumentProb I (outerProduct (Ket j)) false)^fuel := by
  have h := sum_instrumentProb_isDensityOperator
    (instrument (PubliclyInitializedInstrumentCandidate.instrument I j) fuel) hX
  rw [Fintype.sum_bool,failure_probability I j fuel X hX] at h
  linarith

theorem conditional (I : Instrument Bool N D) (j : Fin N) (fuel : ℕ) (hf : 0 < fuel)
    (X : Operator D) (hX : IsDensityOperator X) (hp : 0 < instrumentProb I (outerProduct (Ket j)) true) :
    ∃ hs : 0 < instrumentProb (instrument (PubliclyInitializedInstrumentCandidate.instrument I j) fuel) X true,
      (instrument (PubliclyInitializedInstrumentCandidate.instrument I j) fuel).conditionalState X true hs=
        I.conditionalState (outerProduct (Ket j)) true hp := by
  let s : ℝ := ∑ k ∈ Finset.range fuel, (instrumentProb I (outerProduct (Ket j)) false)^k
  have hq := instrumentProb_nonneg I (outerProduct_posSemidef (Ket j)) false
  have hs : 0 < s := by
    have h := Finset.single_le_sum (s := Finset.range fuel)
      (f := fun k => (instrumentProb I (outerProduct (Ket j)) false)^k)
      (fun k _ => pow_nonneg hq k) (Finset.mem_range.mpr hf)
    simp only [pow_zero] at h
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h
  have hm : instrumentProb (instrument (PubliclyInitializedInstrumentCandidate.instrument I j) fuel) X true=
      s*instrumentProb I (outerProduct (Ket j)) true := by
    rw [instrumentProb,success_branch I j fuel X hX,Matrix.trace_smul,
      trace_branch_eq I (outerProduct_posSemidef _) true,smul_eq_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  have hpos : 0 < instrumentProb (instrument (PubliclyInitializedInstrumentCandidate.instrument I j) fuel) X true := by
    rw [hm]
    exact mul_pos hs hp
  refine ⟨hpos,?_⟩
  rw [Instrument.conditionalState,hm,success_branch I j fuel X hX]
  change (((s*instrumentProb I (outerProduct (Ket j)) true : ℝ) : ℂ)⁻¹) •
    ((s : ℂ) • I.branch true (outerProduct (Ket j)))=_
  rw [smul_smul,Complex.ofReal_mul,_root_.mul_inv_rev]
  have hsn : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [mul_assoc,inv_mul_cancel₀ hsn,mul_one]
  rfl

#print axioms instrument
#print axioms continue_trace
#print axioms success_branch
#print axioms failure_probability
#print axioms success_probability
#print axioms conditional
end Qatlib.FiniteInitializedLoopCandidate
