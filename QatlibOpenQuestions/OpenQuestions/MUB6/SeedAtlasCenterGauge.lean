module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterPhaseLift
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasWholeBallScalarData
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Horizontal gauge error of all 36 actual first-center entry phases
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.CenterPhaseLift

open Metric Matrix
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 NormalBasis NormalGram StoredJacobian.Seed0
open ForcedCompletion.Seed0 (actualH)

noncomputable def rowsCentered (q : Matrix S S ℝ) : Matrix S S ℝ := fun i j => q i j-(∑ k, q i k)/6
noncomputable def colsCentered (q : Matrix S S ℝ) : Matrix S S ℝ := fun i j => q i j-(∑ k, q k j)/6
def sqMass (q : Matrix S S ℝ) : ℝ := ∑ i, ∑ j, (q i j)^2

private theorem mass_mean (x : S→ℝ) : (∑ i, (x i-(∑ k, x k)/6)^2) ≤ ∑ i, (x i)^2 := by
  have e : (∑ i, (x i-(∑ k, x k)/6)^2) = (∑ i, (x i)^2)-(∑ i,x i)^2/6 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    ring
  rw [e]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))

private theorem factor_horizontal (q : Matrix S S ℝ) : NormalBasis.horizontal q=colsCentered (rowsCentered q) := by
  ext i j
  simp only [NormalBasis.horizontal,colsCentered,rowsCentered,Finset.sum_sub_distrib,← Finset.sum_div]
  ring

theorem horizontal_contraction (q : Matrix S S ℝ) : sqMass (NormalBasis.horizontal q) ≤ sqMass q := by
  have row (w : Matrix S S ℝ) : sqMass (rowsCentered w)≤sqMass w :=
    Finset.sum_le_sum fun i _ => mass_mean (w i)
  have col (w : Matrix S S ℝ) : sqMass (colsCentered w)≤sqMass w := by
    unfold sqMass
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => mass_mean (fun i => w i j)
  rw [factor_horizontal]
  exact (col _).trans (row _)

private theorem box_mass (q : Matrix S S ℝ) (b : ℝ) (hb : 0≤b) (h : ∀ i j, |q i j|≤b) :
    sqMass q ≤ 36*b^2 := by
  calc
    _ ≤ ∑ _ : S, ∑ _ : S, b^2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => (sq_le_sq).mpr (by simpa only [abs_of_nonneg hb] using h i j)
    _ = _ := by simp [S]; ring

private theorem mass_add (v w : Matrix S S ℝ) : sqMass (v+w)≤2*sqMass v+2*sqMass w := by
  unfold sqMass
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change (v i j+w i j)^2≤2*(v i j)^2+2*(w i j)^2
  nlinarith only [sq_nonneg (v i j-w i j)]

private theorem horizontal_sub (v w : Matrix S S ℝ) : NormalBasis.horizontal (v-w)=NormalBasis.horizontal v-NormalBasis.horizontal w := by
  ext i j
  simp only [NormalBasis.horizontal,Matrix.sub_apply,Finset.sum_sub_distrib]
  ring

def hRat (q : Matrix S S ℚ) : Matrix S S ℚ := fun i j =>
  q i j-(∑ k, q i k)/6-(∑ k,q k j)/6+(∑ k,∑ l,q k l)/36

def storedDeph : Matrix S S ℚ := Matrix.of (dephase stored)

private theorem stored_roundtrip : ∀ i j, |hRat storedDeph i j-stored i j|≤1/2^40 :=
  by decide +kernel

private theorem cast_hRat (q : Matrix S S ℚ) : NormalBasis.horizontal (lift q)=lift (hRat q) := by
  ext i j
  simp [NormalBasis.horizontal,hRat,lift,Matrix.map_apply]

/-- Convert entrywise physical phase errors into a centered Frobenius bound. -/
theorem matrix_gauge_of_close (H : Matrix S S ℂ) (stored : Matrix S S ℚ)
    (roundtrip : ∀ i j, |hRat (Matrix.of (dephase stored)) i j-stored i j| ≤ 1/2^40) (δ target : ℝ) (δ0 : 0≤δ) (small : δ≤1/2)
    (target0 : 0≤target) (mass : 2*36*(2*δ)^2+2*36*(1/2^40)^2≤target^2)
    (close : ∀ i j : S, ‖H i j-unitPhase (dephase stored i j:ℚ)‖≤δ) :
    ∃ q : Matrix S S ℝ, (∀ i j, (‖H i j‖:ℂ)*unitPhase (q i j) = H i j) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored))≤target := by
  let p := lift (Matrix.of (dephase stored))
  have part (i j : S) : ∃ x, (‖H i j‖:ℂ)*unitPhase x=H i j ∧ |x-p i j| ≤ 2*δ :=
    lift_polar _ _ _ small (close i j)
  choose q eq err using part
  let u : Matrix S S ℝ := Matrix.of q
  have dh : sqMass (u-p) ≤ 36*(2*δ)^2 :=
    box_mass _ _ (mul_nonneg (by norm_num) δ0) (fun i j => err i j)
  have ds : sqMass (NormalBasis.horizontal p-lift stored) ≤ 36*((1:ℝ)/2^40)^2 := by
    apply box_mass _ _ (by norm_num)
    intro i j
    have hp : NormalBasis.horizontal p = lift (hRat (Matrix.of (dephase stored))) := cast_hRat (Matrix.of (dephase stored))
    rw [hp,Matrix.sub_apply]
    change |(hRat (Matrix.of (dephase stored)) i j:ℝ)-(stored i j:ℝ)|≤1/2^40
    have t := (Rat.cast_le (K:=ℝ)).mpr (roundtrip i j)
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using t
  have decomp : NormalBasis.horizontal u-lift stored = NormalBasis.horizontal (u-p) + (NormalBasis.horizontal p-lift stored) := by
    rw [horizontal_sub]; abel
  refine ⟨u,eq,?_⟩
  rw [decomp]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨target0,?_⟩
  have a := mass_add (NormalBasis.horizontal (u-p)) (NormalBasis.horizontal p-lift stored)
  have b := (horizontal_contraction (u-p)).trans dh
  linarith only [a,b,ds,mass]

/-- Convert entrywise physical phase errors into a centered Frobenius bound. -/
theorem center_gauge_of_close (h v : Space) (δ target : ℝ) (δ0 : 0≤δ) (small : δ≤1/2)
    (target0 : 0≤target) (mass : 2*36*(2*δ)^2+2*36*(1/2^40)^2≤target^2)
    (close : ∀ i j : S, ‖actualH h v i j-unitPhase (dephase stored i j:ℚ)‖≤δ) :
    ∃ q : Matrix S S ℝ, (∀ i j, (‖actualH h v i j‖:ℂ)*unitPhase (q i j) = actualH h v i j) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored))≤target :=
  matrix_gauge_of_close (actualH h v) stored stored_roundtrip δ target δ0 small target0 mass close

/-- The prescribed center admits a polar phase matrix on the stored branch, with an
explicit Euclidean/Frobenius error small enough for the first source's final budget. -/
theorem center_gauge (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    ∃ q : Matrix S S ℝ, (∀ i j, (‖actualH h v i j‖:ℂ)*unitPhase (q i j) = actualH h v i j) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored))≤11/5000 := by
  exact center_gauge_of_close h v (1/8192) (11/5000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (actual_phase_close h v hh hv)

theorem unit_center_gauge (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (flat : ∀ i j, ‖actualH h v i j‖=1) :
    ∃ q : Matrix S S ℝ, (∀ i j, unitPhase (q i j)=actualH h v i j) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored))≤11/5000 := by
  obtain ⟨q,hq,le⟩ := center_gauge h v hh hv
  exact ⟨q,fun i j => by simpa only [flat,Complex.ofReal_one,one_mul] using hq i j,le⟩

def relaxedCenterGauge : WholeBall.Bounds := {WholeBall.Seed0.source with gapP := 11/5000, l3 := 8}
theorem relaxed_gauge_passes : relaxedCenterGauge.passes = true := by decide +kernel

end QatlibOpenQuestions.MUB6.SeedAtlas.CenterPhaseLift
