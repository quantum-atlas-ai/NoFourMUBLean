module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.NativeRationalMedian
public import QatlibOpenQuestions.Concepts.ResolventCompiler.IndependentBadRecordBudget

@[expose] public section

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-! OQ local candidate. Confidence amplification for the actual finite
rational median, assuming only a constant bad-event mass for one draw.
The binary schedule is an integer computation with explicit constants. -/
set_option autoImplicit false
namespace Qatlib.NativeMedianConcentrationCandidate
open NativeRationalMedianCandidate
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

theorem median_tail (p : FinDist X) (f : X → ℚ) (r : ℕ) (θ ε : ℝ) (hε : 0 ≤ ε)
    (hb : (∑ x ∈ Finset.univ.filter (fun x => ε < |(f x : ℝ)-θ|), p.prob x) ≤ (1/5 : ℝ)) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin (2*r+1) → X =>
      ε < |(median r (fun i => f (ω i)) : ℝ)-θ|), p.probOf ω) ≤ (2 : ℝ)^(2*r+1)*(1/5 : ℝ)^(r+1) := by
  have hsub : (Finset.univ.filter (fun ω : Fin (2*r+1) → X => ε < |(median r (fun i => f (ω i)) : ℝ)-θ|)) ⊆
      Finset.univ.filter (fun ω => r+1 ≤ (Finset.univ.filter (fun i => ε < |(f (ω i) : ℝ)-θ|)).card) := by
    intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,majority r _ θ ε hε (Finset.mem_filter.mp hω).2⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ =>
    Finset.prod_nonneg (fun i _ => p.nonneg (ω i)))).trans
    (IndependentBadRecordBudgetCandidate.many_bad p (fun x => ε < |(f x : ℝ)-θ|)
      (2*r+1) (r+1) (1/5) (by norm_num) (by norm_num) hb)

theorem tail_identity (r : ℕ) :
    (2 : ℝ)^(2*r+1)*(1/5 : ℝ)^(r+1)=(2/5 : ℝ)*(4/5 : ℝ)^r := by
  rw [pow_add,pow_mul,pow_succ]
  norm_num
  calc
    _ = (2/5 : ℝ)*((4 : ℝ)^r*(1/5 : ℝ)^r) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

theorem binary_tail (s : ℕ) :
    (2 : ℝ)^(2*(4*s)+1)*(1/5 : ℝ)^(4*s+1) ≤ (2/5 : ℝ)*((2 : ℝ)^s)⁻¹ := by
  rw [tail_identity,pow_mul]
  have h : (4/5 : ℝ)^4 ≤ 1/2 := by norm_num
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h s) (by norm_num : (0 : ℝ) ≤ 2/5)
  simpa only [one_div,inv_pow] using hp

#print axioms median_tail
#print axioms tail_identity
#print axioms binary_tail
end Qatlib.NativeMedianConcentrationCandidate
