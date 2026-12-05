module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. Sequentially repeat an actual instrument and
retain the complete ordered record. A trace-reset law proves its product
record probabilities for arbitrary input, including zero-mass histories.
The product law is a theorem of the CP execution, not its definition. -/
set_option autoImplicit false
namespace Qatlib.FreshRecordInstrumentCandidate
open Matrix

variable {R : Type} [Fintype R] {D : ℕ}

noncomputable def rename {A B : Type} [Fintype A] [Fintype B]
    (I : Instrument A D D) (e : A ≃ B) : Instrument B D D :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches (fun b => I.branch (e.symm b)) (fun b => I.cp (e.symm b)) (by
    intro X
    rw [e.symm.sum_comp (fun a => I.branch a X),I.total])

noncomputable def empty : Instrument (Fin 0 → R) D D :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches (fun _ => conjBranch (1 : Operator D))
    (fun _ => completelyPositive_conjBranch _) (by
      intro X
      simp)

noncomputable def trials (I : Instrument R D D) : (n : ℕ) → Instrument (Fin n → R) D D
  | 0 => empty
  | n+1 => rename (I.seq (trials I n)) (Fin.consEquiv (fun _ : Fin (n+1) => R))

theorem trace_product (I : Instrument R D D) (q : R → ℝ)
    (hI : ∀ X : Operator D, ∀ r, Matrix.trace (I.branch r X)=(q r : ℂ)*Matrix.trace X)
    (n : ℕ) (ω : Fin n → R) (X : Operator D) :
    Matrix.trace ((trials I n).branch ω X)=(∏ i : Fin n, (q (ω i) : ℂ))*Matrix.trace X := by
  induction n generalizing X with
  | zero => simp [trials,empty,Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches]
  | succ n ih =>
    change Matrix.trace ((trials I n).branch (Fin.tail ω) (I.branch (ω 0) X))=_
    rw [ih,hI,Fin.prod_univ_succ]
    simp only [Fin.tail]
    ring

theorem probability (I : Instrument R D D) (q : R → ℝ)
    (hI : ∀ X : Operator D, ∀ r, Matrix.trace (I.branch r X)=(q r : ℂ)*Matrix.trace X)
    (n : ℕ) (ω : Fin n → R) (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    instrumentProb (trials I n) ρ ω=∏ i : Fin n, q (ω i) := by
  rw [instrumentProb,trace_product I q hI,hρ.2,mul_one,← Complex.ofReal_prod,Complex.ofReal_re]

#print axioms trace_product
#print axioms probability
end Qatlib.FreshRecordInstrumentCandidate
