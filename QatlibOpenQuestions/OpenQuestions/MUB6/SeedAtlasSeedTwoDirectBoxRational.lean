module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoDirectBoxData
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed2.DirectBox
open NormalBasis (xscale denominator)
open NormalGram (K N)
open FirstTangent.Seed2 (tWeight tRadius)

def midpoint (i : K) (k : Fin 6) : ℚ := (tWeight i k:ℚ)/2^62
def radius (i : K) (k : Fin 6) : ℚ := (tRadius i k:ℚ)/2^49
def difference (i : K) (k : Fin 6) (j : N) : ℚ := (diffNum i k j:ℚ)/(xscale:ℚ)

private theorem mid_eq (i : K) (j : N) :
    (∑ k, midpoint i k*difference i k j)=(midNum i j:ℚ)/(scale:ℚ) := by
  rw [midNum,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [midpoint,difference,Int.cast_mul,scale,Int.cast_pow,Int.cast_ofNat,div_mul_div_comm]

private theorem rad_eq (i : K) (j : N) :
    (∑ k, radius i k*|difference i k j|)=(radNum i j:ℚ)/(scale:ℚ) := by
  rw [radNum,Int.cast_mul,Int.cast_sum,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [radius,difference,abs_div,abs_of_pos (show (0:ℚ)< xscale by norm_num [xscale,denominator])]
  simp only [Int.cast_mul,Int.cast_abs,scale,Int.cast_pow,Int.cast_ofNat]
  field_simp

theorem rational_entry (i : K) (j : N) :
    |NormalGram.Seed2.reference i j-(∑ k,midpoint i k*difference i k j)|+
      (∑ k,radius i k*|difference i k j|) ≤ (1/4096:ℚ) := by
  have s : (0:ℚ)< scale := by norm_num [scale,xscale,denominator]
  have e : (refNum i j:ℚ)/4096-(midNum i j:ℚ)/(scale:ℚ) =
      ((refNum i j:ℚ)*(scale:ℚ)-4096*(midNum i j:ℚ))/(4096*(scale:ℚ)) := by
    field_simp
  have r : (radNum i j:ℚ)/(scale:ℚ)=4096*(radNum i j:ℚ)/(4096*(scale:ℚ)) := by
    field_simp
  rw [ref_binding,mid_eq,rad_eq,e,r,abs_div,abs_of_pos (mul_pos (by norm_num) s),←add_div]
  apply (div_le_iff₀ (mul_pos (by norm_num) s)).mpr
  have q : |4096*midNum i j-refNum i j*scale|+4096*radNum i j ≤ scale :=
    of_decide_eq_true (all_entries i j)
  have h : |4096*(midNum i j:ℚ)-(refNum i j:ℚ)*(scale:ℚ)|+
      4096*(radNum i j:ℚ) ≤ (scale:ℚ) := by exact_mod_cast q
  rw [abs_sub_comm] at h
  linarith only [h]

#print axioms rational_entry
run_cmd do
  for ax in ← Lean.collectAxioms ``rational_entry do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed2.DirectBox
