module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRowPairs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global squared variation bounds for the fifteen complex row Gram equations
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.GramVariation

open StoredJacobian

abbrev Phase := Matrix I6 I6 ℝ

def energy (v : Phase) : ℝ := ∑ k, ∑ i, (v i k)^2
def delta (v : Phase) (p : P) (k : I6) : ℝ := v (rows p).1 k-v (rows p).2 k
def pairEnergy (v : Phase) (p : P) : ℝ := ∑ k, delta v p k^2

theorem energy_nonneg (v : Phase) : 0 ≤ energy v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem pair_nonneg (v : Phase) (p : P) : 0 ≤ pairEnergy v p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem pair_identity (x : I6→ℝ) :
    (∑ p : P, (x (rows p).1-x (rows p).2)^2) = 6*(∑ i, (x i)^2)-(∑ i, x i)^2 := by
  have six (f : I6 → ℝ) : (∑ i, f i) = f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  rw [six,six]
  simp only [Fin.sum_univ_succ,rows,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  ring

/-- Six, rather than fifteen, controls the sum of all unordered row-difference energies. -/
theorem sum_pair_energy (v : Phase) : (∑ p, pairEnergy v p) ≤ 6*energy v := by
  unfold pairEnergy energy
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  simpa only [delta,pair_identity fun i => v i k] using
    (sub_le_self (6*∑ i, (v i k)^2) (sq_nonneg (∑ i, v i k)))

theorem single_pair_energy (v : Phase) (p : P) : pairEnergy v p ≤ 2*energy v := by
  unfold pairEnergy energy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({(rows p).1,(rows p).2}:Finset I6))
    (f:=fun i => (v i k)^2) (fun _ _ _ => sq_nonneg _)
  simp [different_rows p] at h
  unfold delta
  nlinarith only [h,sq_nonneg (v (rows p).1 k+v (rows p).2 k)]

noncomputable def bilinear (z : P → I6 → ℂ) (v w : Phase) (p : P) : ℂ :=
  ∑ k, z p k * ((delta v p k * delta w p k:ℝ):ℂ)
noncomputable def trilinear (z : P → I6 → ℂ) (v w t : Phase) (p : P) : ℂ :=
  ∑ k, z p k * ((delta v p k * delta w p k * delta t p k:ℝ):ℂ)

private theorem weighted_sum (z : I6→ℂ) (x y : I6→ℝ) (one : ∀ k, ‖z k‖ ≤ 1) :
    ‖∑ k, z k*((x k*y k:ℝ):ℂ)‖^2 ≤ (∑ k, (x k)^2) * ∑ k, (y k)^2 := by
  have h : ‖∑ k, z k*((x k*y k:ℝ):ℂ)‖ ≤ ∑ k, |x k| * |y k| := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_right (one k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (one_mul _)
  have sch := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => |x k|) (fun k => |y k|)
  simp only [sq_abs] at sch
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans sch

private theorem bilinear_pair (z : P → I6 → ℂ) (hz : ∀ p k, ‖z p k‖ ≤ 1) (v w : Phase) (p : P) :
    ‖bilinear z v w p‖^2 ≤ pairEnergy v p * pairEnergy w p :=
  weighted_sum (z p) (delta v p) (delta w p) (hz p)

private theorem trilinear_pair (z : P → I6 → ℂ) (hz : ∀ p k, ‖z p k‖ ≤ 1) (v w t : Phase) (p : P) :
    ‖trilinear z v w t p‖^2 ≤ pairEnergy v p * pairEnergy w p * pairEnergy t p := by
  have c := weighted_sum (z p) (fun k => delta v p k*delta w p k) (delta t p) (hz p)
  apply c.trans
  apply mul_le_mul_of_nonneg_right _ (pair_nonneg t p)
  unfold pairEnergy
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- The squared norm of the unprojected source's second derivative expression is at most 12
times the product of the squared Frobenius norms. -/
theorem bilinear_global (z : P → I6 → ℂ) (hz : ∀ p k, ‖z p k‖ ≤ 1) (v w : Phase) :
    (∑ p, ‖bilinear z v w p‖^2) ≤ 12*energy v*energy w := by
  calc
    _ ≤ ∑ p, (2*energy v)*pairEnergy w p := Finset.sum_le_sum fun p _ =>
      (bilinear_pair z hz v w p).trans (mul_le_mul_of_nonneg_right (single_pair_energy v p) (pair_nonneg w p))
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ (2*energy v)*(6*energy w) := mul_le_mul_of_nonneg_left (sum_pair_energy w) (mul_nonneg (by norm_num) (energy_nonneg v))
    _ = _ := by ring

/-- The corresponding global upper bound used for the third derivative is 2 sqrt 6. -/
theorem trilinear_global (z : P → I6 → ℂ) (hz : ∀ p k, ‖z p k‖ ≤ 1) (v w t : Phase) :
    (∑ p, ‖trilinear z v w t p‖^2) ≤ 24*energy v*energy w*energy t := by
  calc
    _ ≤ ∑ p, ((2*energy v)*(2*energy w))*pairEnergy t p := Finset.sum_le_sum fun p _ =>
      (trilinear_pair z hz v w t p).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (single_pair_energy v p) (single_pair_energy w p) (pair_nonneg w p)
          (mul_nonneg (by norm_num) (energy_nonneg v))) (pair_nonneg t p))
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ ((2*energy v)*(2*energy w))*(6*energy t) :=
      mul_le_mul_of_nonneg_left (sum_pair_energy t) (mul_nonneg (mul_nonneg (by norm_num) (energy_nonneg v)) (mul_nonneg (by norm_num) (energy_nonneg w)))
    _ = _ := by ring


noncomputable def phasor (q : Phase) (p : P) (k : I6) : ℂ :=
  Complex.exp ((delta q p k:ℂ)*Complex.I)

noncomputable def gramCurve (q v : Phase) (c : P → I6 → ℂ) (p : P) (s : ℝ) : ℂ :=
  ∑ k, Complex.exp (((delta q p k+s*delta v p k:ℝ):ℂ)*Complex.I) * c p k

/-- Differentiating a row overlap in one real direction multiplies each unit phasor by
the actual corresponding row difference and i.  The coefficients allow repeated differentiation. -/
theorem gramCurve_derivative (q v : Phase) (c : P → I6 → ℂ) (p : P) :
    HasDerivAt (gramCurve q v c p) (∑ k, phasor q p k*((delta v p k:ℂ)*Complex.I)*c p k) 0 := by
  apply HasDerivAt.fun_sum
  intro k _
  have d : HasDerivAt (fun s : ℝ => delta q p k+s*delta v p k) (delta v p k) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (delta v p k)).const_add (delta q p k)
  simpa [phasor] using ((d.ofReal_comp.mul_const Complex.I).cexp).mul_const (c p k)

theorem d2_gram (q v w : Phase) (p : P) :
    HasDerivAt (gramCurve q w (fun p k => Complex.I*(delta v p k:ℂ)) p)
      (bilinear (fun p k => -phasor q p k) v w p) 0 := by
  convert gramCurve_derivative q w (fun p k => Complex.I*(delta v p k:ℂ)) p using 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [Complex.ofReal_mul,neg_mul]
  rw [show phasor q p k*((delta w p k:ℂ)*Complex.I)*(Complex.I*(delta v p k:ℂ)) =
    (Complex.I*Complex.I)*(phasor q p k*(delta v p k:ℂ)*(delta w p k:ℂ)) by ring,Complex.I_mul_I]
  ring

theorem d3_gram (q v w t : Phase) (p : P) :
    HasDerivAt (gramCurve q t (fun p k => -((delta v p k*delta w p k : ℝ):ℂ)) p)
      (trilinear (fun p k => -Complex.I*phasor q p k) v w t p) 0 := by
  convert gramCurve_derivative q t (fun p k => -((delta v p k*delta w p k : ℝ):ℂ)) p using 1
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  ring

theorem gram_d2_bound (q v w : Phase) :
    (∑ p, ‖bilinear (fun p k => -phasor q p k) v w p‖^2) ≤ 12*energy v*energy w :=
  bilinear_global _ (fun p k => by simp [phasor,Complex.norm_exp]) _ _

theorem gram_d3_bound (q v w t : Phase) :
    (∑ p, ‖trilinear (fun p k => -Complex.I*phasor q p k) v w t p‖^2) ≤ 24*energy v*energy w*energy t :=
  trilinear_global _ (fun p k => by simp [phasor,Complex.norm_exp]) _ _ _

/-- One complex output per unordered row pair has exactly the source's thirty-real-output norm. -/
theorem output_energy (z : P → ℂ) :
    (∑ p, ‖z p‖^2) = (∑ p, (z p).re^2) + ∑ p, (z p).im^2 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem gram_d2_norm (q v w : Phase) :
    Real.sqrt (∑ p, ‖bilinear (fun p k => -phasor q p k) v w p‖^2) ≤
      (2*Real.sqrt 3)*Real.sqrt (energy v)*Real.sqrt (energy w) := by
  have h := Real.sqrt_le_sqrt (gram_d2_bound q v w)
  have a : (0:ℝ) ≤ 12*energy v := mul_nonneg (by norm_num) (energy_nonneg v)
  rw [Real.sqrt_mul a,Real.sqrt_mul (by norm_num : (0:ℝ)≤12)] at h
  have c : Real.sqrt 12 = 2*Real.sqrt 3 := by
    rw [show (12:ℝ)=4*3 by norm_num,Real.sqrt_mul (by norm_num)]
    have d : Real.sqrt 4 = 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤4),Real.sqrt_nonneg 4]
    rw [d]
  rwa [c] at h

theorem gram_d3_norm (q v w t : Phase) :
    Real.sqrt (∑ p, ‖trilinear (fun p k => -Complex.I*phasor q p k) v w t p‖^2) ≤
      (2*Real.sqrt 6)*Real.sqrt (energy v)*Real.sqrt (energy w)*Real.sqrt (energy t) := by
  have h := Real.sqrt_le_sqrt (gram_d3_bound q v w t)
  have a : (0:ℝ) ≤ 24*energy v := mul_nonneg (by norm_num) (energy_nonneg v)
  have b := mul_nonneg a (energy_nonneg w)
  rw [Real.sqrt_mul b,Real.sqrt_mul a,Real.sqrt_mul (by norm_num : (0:ℝ)≤24)] at h
  have c : Real.sqrt 24 = 2*Real.sqrt 6 := by
    rw [show (24:ℝ)=4*6 by norm_num,Real.sqrt_mul (by norm_num)]
    have d : Real.sqrt 4 = 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤4),Real.sqrt_nonneg 4]
    rw [d]
  rwa [c] at h

end QatlibOpenQuestions.MUB6.SeedAtlas.GramVariation
