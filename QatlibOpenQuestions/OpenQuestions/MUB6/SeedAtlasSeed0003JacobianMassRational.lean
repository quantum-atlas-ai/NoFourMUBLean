module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003JacobianMassData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed3.JacobianMass
open NormalBasis (xscale denominator)
open NormalGram (K N)

def midpoint (i : K) (k : Fin 6) : ℚ := (weightNum i k:ℚ)/2^62
def radius (i : K) (k : Fin 6) : ℚ := (radiusNum i k:ℚ)/2^49
def difference (i : K) (k : Fin 6) (j : N) : ℚ := (diffNum i k j:ℚ)/(xscale:ℚ)
def delta (i : K) (j : N) : ℚ := (errorNum i j:ℚ)/(4096*(scale:ℚ))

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
    |QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed3.reference i j-(∑ k,midpoint i k*GenericJacobianBox.d i k j)|+
      (∑ k,radius i k*|GenericJacobianBox.d i k j|) ≤ delta i j := by
  change |QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed3.reference i j-(∑ k,midpoint i k*difference i k j)|+
      (∑ k,radius i k*|difference i k j|) ≤ delta i j
  have s : (0:ℚ)< scale := by norm_num [scale,xscale,denominator]
  have e : (refNum i j:ℚ)/4096-(midNum i j:ℚ)/(scale:ℚ) =
      ((refNum i j:ℚ)*(scale:ℚ)-4096*(midNum i j:ℚ))/(4096*(scale:ℚ)) := by field_simp
  have r : (radNum i j:ℚ)/(scale:ℚ)=4096*(radNum i j:ℚ)/(4096*(scale:ℚ)) := by field_simp
  rw [ref_binding,mid_eq,rad_eq,e,r,abs_div,abs_of_pos (mul_pos (by norm_num) s),←add_div,delta,error_checked]
  push_cast
  rw [abs_sub_comm]

theorem delta_le (i : K) (j : N) : delta i j ≤ (1/4096:ℚ) := by
  have hpos : (0:ℚ)<4096*(scale:ℚ) := by norm_num [scale,xscale,denominator]
  apply (div_le_iff₀ hpos).mpr
  have h : (errorNum i j:ℚ) ≤ (scale:ℚ) := by exact_mod_cast max_checked i j
  linarith only [h]

theorem rational_mass : (∑ i, ∑ j, delta i j^2) ≤ ((967/500000):ℚ)^2 := by
  have h : ((∑ i, ∑ j, errorNum i j^2 : ℤ):ℚ)*(500000:ℚ)^2 ≤
      (967:ℚ)^2*(4096*(scale:ℚ))^2 := by exact_mod_cast mass_checked
  have hpos : (0:ℚ)<4096*(scale:ℚ) := by norm_num [scale,xscale,denominator]
  simp only [delta,div_pow,←Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  push_cast at h
  have h' : (∑ i, ∑ j, (errorNum i j:ℚ)^2) ≤ ((967/500000):ℚ)^2*(4096*(scale:ℚ))^2 := by
    linarith only [h]
  simpa only [div_pow] using h'

#print axioms rational_entry
#print axioms rational_mass
run_cmd do
  for decl in [``rational_entry,``delta_le,``rational_mass] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.ExactCenterGram.Seed3.JacobianMass
