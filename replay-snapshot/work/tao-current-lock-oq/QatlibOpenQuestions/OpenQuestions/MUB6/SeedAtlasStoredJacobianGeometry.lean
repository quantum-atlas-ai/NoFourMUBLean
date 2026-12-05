module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStoredJacobian
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenBasis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The free-coordinate matrix differentiates the actual real and imaginary row Gram sums
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian

open NormalGram NormalBasis

noncomputable def variation (p : P) (j : N) (k : I6) : ℝ :=
  let h := (if k=(freeCell j).2.succ then (1:ℝ) else 0)-1/6
  (if (rows p).1=(freeCell j).1.succ then h else 0) -
    (if (rows p).2=(freeCell j).1.succ then h else 0)

private theorem pad_single (p : C) (i j : I6) :
    pad (fun a b => if (a,b)=p then 1 else 0) i j =
    (if i=p.1.succ then if j=p.2.succ then 1 else 0 else 0) := by
  have z (n : Fin 5) : (0:Fin 6) ≠ n.succ := (Fin.succ_ne_zero n).symm
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [pad,Prod.ext_iff,ite_and,z]

/-- A difference of two rows of the true horizontal basis vector cancels its column and global means. -/
theorem coordinate_row_difference (p : P) (j : N) (k : I6) :
    coordinate (freeCell j) (rows p).1 k - coordinate (freeCell j) (rows p).2 k = variation p j k := by
  simp only [coordinate,horizontal,pad_single,variation]
  split_ifs <;> simp_all
  ring

theorem frozen_row_difference (p : P) (j : N) (k : I6) :
    normalColumn j (rows p).1 k - normalColumn j (rows p).2 k =
      ∑ a, variation p a k * frozen a j := by
  simp only [normalColumn,← Finset.sum_sub_distrib,← sub_mul,coordinate_row_difference]

private theorem sum_variation (f : I6 → ℝ) (i : K) (j : N) :
    (∑ k, f k * variation (rowIndex i) j k) = linearGram (fun _ => f) i j := by
  have proj : (∑ k : I6, f k*((if k=(freeCell j).2.succ then 1 else 0)-1/6)) =
      f (freeCell j).2.succ - (∑ k, f k)/6 := by
    simp [mul_sub,Finset.sum_sub_distrib,mul_ite,div_eq_mul_inv,← Finset.sum_mul]
  have opposite : (∑ k : I6, f k*(1/6-(if k=(freeCell j).2.succ then 1 else 0))) =
      (∑ k, f k)/6 - f (freeCell j).2.succ := by
    simp [mul_sub,Finset.sum_sub_distrib,mul_ite,div_eq_mul_inv,← Finset.sum_mul]
  simp only [linearGram,variation]
  split_ifs <;> simp_all

theorem sum_variation_general (f : K → I6 → ℝ) (i : K) (j : N) :
    (∑ k, f i k * variation (rowIndex i) j k) = linearGram f i j := by
  simpa only [linearGram] using sum_variation (f i) i j

/-- Along any normal phase displacement, these are the real (rows 0–14) and imaginary
(rows 15–29) parts of the fifteen overlaps of pairs of rows of the phase matrix. -/
noncomputable def gramCurve (q : Matrix I6 I6 ℝ) (i : K) (v : I6 → ℝ) (t : ℝ) : ℝ :=
  ∑ k, if isImag i then Real.sin (angle q (rowIndex i) k + t*v k)
    else Real.cos (angle q (rowIndex i) k + t*v k)

private theorem gramCurve_diff (q : Matrix I6 I6 ℝ) (i : K) (v : I6 → ℝ) :
    HasDerivAt (gramCurve q i v) (∑ k, trigWeight (isImag i) (angle q (rowIndex i) k)*v k) 0 := by
  apply HasDerivAt.fun_sum
  intro k _
  let h := angle q (rowIndex i) k
  have d : HasDerivAt (fun t : ℝ => h+t*v k) (v k) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v k)).const_add h
  cases e : isImag i
  · simpa [e,trigWeight,h] using d.cos
  · simpa [e,trigWeight,h] using d.sin

/-- Each entry is the genuine derivative in a basis direction of the unfrozen free phase space. -/
theorem gramCurve_free (q : Matrix I6 I6 ℝ) (i : K) (j : N) :
    HasDerivAt (gramCurve q i (variation (rowIndex i) j)) (actualJac q i j) 0 := by
  simpa only [sum_variation,actualJac,linearGram] using gramCurve_diff q i (variation (rowIndex i) j)

/-- The release's concrete JX, in its original normal-coordinate order. -/
noncomputable def frozenJac (q : Matrix I6 I6 ℝ) : Matrix K N ℝ := actualJac q * frozen

theorem gramCurve_frozen (q : Matrix I6 I6 ℝ) (i : K) (j : N) :
    HasDerivAt (gramCurve q i (fun k =>
      normalColumn j (rows (rowIndex i)).1 k - normalColumn j (rows (rowIndex i)).2 k))
      (frozenJac q i j) 0 := by
  have h := gramCurve_diff q i (fun k =>
    normalColumn j (rows (rowIndex i)).1 k - normalColumn j (rows (rowIndex i)).2 k)
  convert h using 1
  simp only [frozenJac,Matrix.mul_apply,frozen_row_difference,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul]
  congr 1
  exact (sum_variation (fun k => trigWeight (isImag i) (angle q (rowIndex i) k)) i a).symm

end QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian
