module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenBasis
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenFrameData
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform Euclidean operator bound for the actual frozen 36 by 21 normal matrix
oq_supports: mub6
-/

@[expose] public section

open Matrix

namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis

noncomputable def frame : Matrix Cell I ℝ := fun p j => normalColumn j p.1 p.2

private theorem atomic (a : C) (i j : Fin 6) :
    pad (fun k l => if (k,l)=a then 1 else 0) i j =
    (if i=a.1.succ then if j=a.2.succ then 1 else 0 else 0) := by
  have z (n : Fin 5) : (0:Fin 6)≠n.succ := (Fin.succ_ne_zero n).symm
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [pad,Prod.ext_iff,ite_and,z]

theorem coordinate_int (a : C) (p : Cell) : coordinate a p.1 p.2=(coordInt a p:ℝ)/36 := by
  simp only [coordinate,horizontal,atomic]
  by_cases i : p.1=a.1.succ <;> by_cases j : p.2=a.2.succ <;>
    simp [coordInt,i,j] <;> norm_num

theorem frame_int (p : Cell) (j : I) : frame p j = (xnum p j:ℝ)/(xscale:ℝ) := by
  change (∑ k, coordinate (freeCell k) p.1 p.2 * frozen k j) = _
  rw [bindingX]
  simp only [coordinate_int,frozen,Matrix.smul_apply,RingHom.mapMatrix_apply,Matrix.map_apply,Int.coe_castRingHom,
    smul_eq_mul,xscale,Int.cast_mul,Int.cast_sum,Int.cast_ofNat]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

private theorem scale_pos : 0<(xscale:ℝ) := by exact_mod_cast (show (0:ℤ)<xscale by decide +kernel)

theorem frame_gram_int (i j : I) : (frameᵀ*frame) i j = (gnum i j:ℝ)/(xscale:ℝ)^2 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,frame_int,gnum,Int.cast_sum,Int.cast_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem frame_gram_error (i j : I) :
    |(frameᵀ*frame-(1:Matrix I I ℝ)) i j|≤1/10^12 := by
  rw [Matrix.sub_apply,frame_gram_int]
  have pos := sq_pos_of_pos scale_pos
  by_cases eq : i=j
  · subst i
    have qi : |gnum j j-xscale^2| * 10^12 ≤ xscale^2 := by
      simpa only [ite_true,eq_self] using gram_entry_close j j
    have qr : |(gnum j j:ℝ)-(xscale:ℝ)^2| * 10^12 ≤ (xscale:ℝ)^2 := by exact_mod_cast qi
    rw [Matrix.one_apply_eq,show (gnum j j:ℝ)/(xscale:ℝ)^2-1 =
      ((gnum j j:ℝ)-(xscale:ℝ)^2)/(xscale:ℝ)^2 by rw [sub_div,div_self (ne_of_gt pos)]]
    rw [abs_div,abs_of_pos pos]
    apply (div_le_iff₀ pos).mpr
    linarith only [qr]
  · have qi : |gnum i j| * 10^12 ≤ xscale^2 := by
      simpa [eq] using gram_entry_close i j
    have qr : |(gnum i j:ℝ)| * 10^12 ≤ (xscale:ℝ)^2 := by exact_mod_cast qi
    rw [Matrix.one_apply_ne eq,sub_zero,abs_div,abs_of_pos pos]
    apply (div_le_iff₀ pos).mpr
    linarith only [qr]

/-- In source order, the squared 2-norm of Xv is within 21×10⁻¹² of the squared norm of v. -/
theorem frame_energy (x : I→ℝ) :
    (∑ p : Cell, ((frame*ᵥx) p)^2) ≤ (1+21/10^12)*∑ i, (x i)^2 := by
  let g := frameᵀ*frame-(1:Matrix I I ℝ)
  let s : ℝ := ∑ i, |x i|
  have row (i : I) : |(g*ᵥx) i|≤(1/10^12)*s := by
    change |∑ j, g i j*x j|≤_
    calc
      _ ≤ ∑ j, |g i j*x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (1/10^12)*|x j| := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (frame_gram_error i j) (abs_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have err : x ⬝ᵥ (g*ᵥx) ≤ (1/10^12)*s^2 := by
    calc
      _ ≤ ∑ j, |x j*(g*ᵥx) j| := Finset.sum_le_sum fun j _ => le_abs_self _
      _ ≤ ∑ j, |x j| * ((1/10^12)*s) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (row j) (abs_nonneg _)
      _ = s*((1/10^12)*s) := (Finset.sum_mul ..).symm
      _ = _ := by ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _:I => (1:ℝ)) (fun i => |x i|)
  have mean : s^2 ≤ 21*∑ i, (x i)^2 := by simpa only [s,one_mul,one_pow,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one,sq_abs] using cs
  have energy : (∑ p : Cell, ((frame*ᵥx) p)^2) = x ⬝ᵥ ((frameᵀ*frame)*ᵥx) := by
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]
    simp [dotProduct,pow_two]
  have rem : x ⬝ᵥ (g*ᵥx) = x ⬝ᵥ ((frameᵀ*frame)*ᵥx) - ∑ i, (x i)^2 := by
    simp only [g,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub]
    congr 1
    simp [dotProduct,pow_two]
  rw [energy]
  linarith only [err,mean,rem]

def frameBound : ℚ := 1+1/10^10

theorem frame_operator_bound (x : I→ℝ) :
    Real.sqrt (∑ p : Cell, ((frame*ᵥx) p)^2) ≤ (frameBound:ℝ)*Real.sqrt (∑ i,(x i)^2) := by
  have hx : 0≤∑ i, (x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy : 0≤∑ p : Cell, ((frame*ᵥx) p)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bf : (0:ℝ)≤frameBound := by norm_num [frameBound]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg bf (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt hy,mul_pow,Real.sq_sqrt hx]
  apply (frame_energy x).trans
  apply mul_le_mul_of_nonneg_right _ hx
  norm_num [frameBound]

end QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis
