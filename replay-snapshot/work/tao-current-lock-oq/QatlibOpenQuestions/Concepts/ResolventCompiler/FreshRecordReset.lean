module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.FreshRecordInstrument

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. A nonempty sequence of trace-reset trials
retains the complete ordered record and ends in the same public density
on every positive-probability branch. -/
set_option autoImplicit false
namespace Qatlib.FreshRecordResetCandidate
open Matrix FreshRecordInstrumentCandidate

variable {R : Type} [Fintype R] {D : ℕ}

theorem branch (I : Instrument R D D) (q : R → ℝ) (σ : Operator D)
    (hσ : IsDensityOperator σ)
    (hI : ∀ X : Operator D, ∀ r, I.branch r X=Matrix.trace X • ((q r : ℂ) • σ))
    (n : ℕ) (ω : Fin (n+1) → R) (X : Operator D) :
    (trials I (n+1)).branch ω X=Matrix.trace X • ((∏ i : Fin (n+1), (q (ω i) : ℂ)) • σ) := by
  have ht : ∀ X : Operator D, ∀ r, Matrix.trace (I.branch r X)=(q r : ℂ)*Matrix.trace X := by
    intro X r
    rw [hI,Matrix.trace_smul,Matrix.trace_smul,hσ.2]
    simp only [smul_eq_mul,mul_one]
    exact mul_comm _ _
  induction n generalizing X with
  | zero =>
    change (trials I 0).branch (Fin.tail ω) (I.branch (ω 0) X)=_
    simpa [trials,empty,Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches] using hI X (ω 0)
  | succ n ih =>
    change (trials I (n+1)).branch (Fin.tail ω) (I.branch (ω 0) X)=_
    rw [ih,ht,Fin.prod_univ_succ (fun i : Fin (n+1+1) => (q (ω i) : ℂ))]
    simp only [smul_smul,Fin.tail]
    congr 1
    ring

theorem conditional (I : Instrument R D D) (q : R → ℝ) (σ : Operator D)
    (hσ : IsDensityOperator σ)
    (hI : ∀ X : Operator D, ∀ r, I.branch r X=Matrix.trace X • ((q r : ℂ) • σ))
    (n : ℕ) (ω : Fin (n+1) → R) (ρ : Operator D) (hρ : IsDensityOperator ρ)
    (hp : 0 < instrumentProb (trials I (n+1)) ρ ω) :
    (trials I (n+1)).conditionalState ρ ω hp=σ := by
  have hb := branch I q σ hσ hI n ω ρ
  rw [hρ.2,one_smul,← Complex.ofReal_prod] at hb
  have hm : instrumentProb (trials I (n+1)) ρ ω=∏ i : Fin (n+1), q (ω i) := by
    rw [instrumentProb,hb,Matrix.trace_smul,hσ.2]
    simp only [smul_eq_mul,mul_one,Complex.ofReal_re]
  have hn : ((∏ i : Fin (n+1), q (ω i) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by simpa only [hm] using hp))
  rw [Instrument.conditionalState,hb,hm,smul_smul,inv_mul_cancel₀ hn,one_smul]

#print axioms branch
#print axioms conditional
end Qatlib.FreshRecordResetCandidate
