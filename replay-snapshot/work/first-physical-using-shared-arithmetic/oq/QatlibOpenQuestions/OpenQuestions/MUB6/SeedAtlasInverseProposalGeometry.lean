module
import Mathlib.Algebra.BigOperators.Field

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInverseProposalData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasExactCenterGram
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenFrameNorm

/-!
# The dyadic matrix packet uses the actual 30 rows and real normal directions
oq_supports: mub6
-/

@[expose] public section

open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.InverseProposal

open NormalGram NormalBasis StoredJacobian ExactCenterGram

def aq : Matrix K N ℚ := Matrix.of fun i j => (aNum i j:ℚ)/(aScale:ℚ)
def rq : Matrix K N ℚ := Matrix.of fun i j => (rNum i j:ℚ)/(rScale:ℚ)
def wq : Matrix N K ℚ := Matrix.of fun i j => (wNum i j:ℚ)/(wScale:ℚ)
def gq : Matrix N N ℚ := Matrix.of fun i j => (gNum i j:ℚ)/(aScale:ℚ)^2
def residualQ : Matrix N K ℚ := Matrix.of fun i j => (residualNum i j:ℚ)/((aScale:ℚ)^2*wScale)
def diffQ (i : K) (k : Fin 6) (j : N) : ℚ := (normalDiff i k j:ℚ)/(xscale:ℚ)

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

private theorem x_pos : 0<(xscale:ℚ) := by norm_num [xscale,denominator]
private theorem a_pos : 0<aScale := by norm_num [aScale,xscale,denominator]
private theorem r_pos : 0<rScale := by norm_num [rScale,xscale,denominator]
private theorem w_pos : 0<wScale := by norm_num [wScale]

def weightCheck (i : K) (k : Fin 6) : Bool := decide
  ((rawBox i k).m=(weightNum i k:ℚ)/2^62 ∧ (rawBox i k).r=(radiusNum i k:ℚ)/2^49)

private theorem weights_ok : ∀ i k, weightCheck i k=true := by decide +kernel

private theorem weights (i : K) (k : Fin 6) :
    (rawBox i k).m=(weightNum i k:ℚ)/2^62 ∧ (rawBox i k).r=(radiusNum i k:ℚ)/2^49 :=
  of_decide_eq_true (weights_ok i k)

theorem source_geometry (i : K) (j : N) :
    aq i j=(∑ k, (rawBox i k).m*diffQ i k j) ∧
    rq i j=(∑ k, (rawBox i k).r*|diffQ i k j|) := by
  obtain ⟨m,r⟩ := numerator_bindings i j
  constructor
  · change (aNum i j:ℚ)/(aScale:ℚ)=_
    rw [m,Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [(weights i k).1]
    simp only [diffQ,aScale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  · change (rNum i j:ℚ)/(rScale:ℚ)=_
    rw [r,Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    have ak : |diffQ i k j| = |(normalDiff i k j:ℚ)|/(xscale:ℚ) := by
      rw [diffQ,abs_div,abs_of_pos x_pos]
    rw [(weights i k).2,ak]
    simp only [rScale,Int.cast_mul,Int.cast_abs,Int.cast_pow,Int.cast_ofNat,
      div_eq_mul_inv,_root_.mul_inv_rev]
    ring

theorem midpoint_in_box : ∀ i j, |NormalGram.Seed0.reference i j-aq i j| ≤ 1/256 :=
  by decide +kernel

private theorem scaled_square {m n : Type*} [Fintype m] [Fintype n] (a : Matrix m n ℤ)
    (d α β : ℤ) (hd : 0<d) (hb : 0<β) (h : (∑ i, ∑ j, a i j^2)*β^2≤α^2*d^2) :
    (∑ i, ∑ j, ((a i j:ℚ)/(d:ℚ))^2)≤((α:ℚ)/(β:ℚ))^2 := by
  have hq : (∑ i, ∑ j, (a i j:ℚ)^2)*(β:ℚ)^2≤(α:ℚ)^2*(d:ℚ)^2 := by exact_mod_cast h
  have de : (∑ i, ∑ j, ((a i j:ℚ)/(d:ℚ))^2) = (∑ i, ∑ j, (a i j:ℚ)^2)/(d:ℚ)^2 := by
    simp only [div_pow,Finset.sum_div]
  rw [de,div_pow]
  exact (div_le_div_iff₀ (sq_pos_of_pos (by exact_mod_cast hd)) (sq_pos_of_pos (by exact_mod_cast hb))).mpr hq

theorem source_radius : (∑ i, ∑ j, (rq i j)^2) ≤ (301/10^6:ℚ)^2 := by
  have q := scaled_square rNum rScale 301 (10^6) r_pos (by norm_num) radius_square
  simpa only [rq,Matrix.of_apply,Int.cast_pow,Int.cast_ofNat] using q

theorem rational_gram : aqᵀ*aq=gq := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k, ((aNum k i:ℚ)/(aScale:ℚ))*((aNum k j:ℚ)/(aScale:ℚ)))=(gNum i j:ℚ)/(aScale:ℚ)^2
  rw [gram_binding,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [Int.cast_mul]
  ring

theorem rational_normal_equation : aqᵀ-gq*wq=residualQ := by
  ext i k
  rw [Matrix.sub_apply,Matrix.mul_apply]
  change (aNum k i:ℚ)/(aScale:ℚ) - (∑ j, ((gNum i j:ℚ)/(aScale:ℚ)^2)*((wNum j k:ℚ)/(wScale:ℚ))) =
    (residualNum i k:ℚ)/((aScale:ℚ)^2*(wScale:ℚ))
  simp only [residualNum,Int.cast_sub,Int.cast_mul,Int.cast_sum,sub_div,Finset.sum_div]
  congr 1
  · have aa : (aScale:ℚ)≠0 := (show (0:ℚ)<aScale by exact_mod_cast a_pos).ne'
    have ww : (wScale:ℚ)≠0 := (show (0:ℚ)<wScale by exact_mod_cast w_pos).ne'
    field_simp
  · apply Finset.sum_congr rfl
    intro j _
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring

theorem normal_equation_square : (∑ i, ∑ j, (residualQ i j)^2) ≤ (15/10^9:ℚ)^2 := by
  have hd : 0<aScale^2*wScale := mul_pos (sq_pos_of_pos a_pos) w_pos
  have q := scaled_square (Matrix.of residualNum) (aScale^2*wScale) 15 (10^9) hd (by norm_num) residual_square
  simpa only [residualQ,Matrix.of_apply,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using q

end QatlibOpenQuestions.MUB6.SeedAtlas.InverseProposal
