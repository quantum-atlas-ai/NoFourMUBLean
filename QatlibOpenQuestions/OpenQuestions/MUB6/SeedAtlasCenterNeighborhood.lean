module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterOrientation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A four-parameter neighbourhood of actual oriented side roots
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Neighborhood

open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas.Center
open QatlibOpenQuestions.MUB6.SeedAtlas.Trig
open QatlibOpenQuestions.MUB6.SeedAtlas.Orientation
open Metric

def seedDen : ℤ := 2^112
noncomputable def seedRadius : ℝ := 1/(seedDen:ℝ)

private theorem seed_exponents_bound (r : Fin 3) :
    ∑ j : Fin 3, ∑ k : Fin 4, |seedExponents r j k| ≤ (4:ℤ) := by
  have all : ∀ a : Fin 3, ∑ j : Fin 3, ∑ k : Fin 4, |seedExponents a j k| ≤ (4:ℤ) := by decide +kernel
  exact all r

private theorem row_delta (a : Fin 4 → ℤ) (t u : Fin 4 → ℝ) (r : ℝ)
    (hb : ∀ k, |t k-u k|≤r) :
    |angleRow a t-angleRow a u| ≤ (∑ k, |(a k:ℝ)|)*r := by
  have eq : angleRow a t-angleRow a u = ∑ k, (a k:ℝ)*(t k-u k) := by
    simp [angleRow_apply,mul_sub,Finset.sum_sub_distrib]
  rw [eq,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro k _
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)

/-- The Jacobian on the six-dimensional side is independent of the four seed phases.
The inhomogeneous term varies by at most four times their sup-norm change. -/
theorem equations_seed_delta (t u : Fin 4 → ℝ) (z : Space) (r : ℝ) (hr : 0≤r)
    (hb : ∀ k, |t k-u k|≤r) (i : Fin 6) : |equations t z i-equations u z i|≤4*r := by
  let f := if i.val<3 then Real.cos else Real.sin
  let a := seedExponents (pairIndex i)
  have lip (x y : ℝ) : |f x-f y| ≤ |x-y| := by
    by_cases hi : i.val<3
    · simpa [f,hi] using Real.abs_cos_sub_cos_le x y
    · simpa [f,hi] using Real.abs_sin_sub_sin_le x y
  have diff : equations t z i-equations u z i =
      ∑ j, (f (angleRow (a j) t)-f (angleRow (a j) u)) := by
    unfold equations; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [f,a]; ring
  have sum : (∑ j, ∑ k, |(a j k:ℝ)|) ≤ 4 := by
    dsimp only [a]; exact_mod_cast seed_exponents_bound (pairIndex i)
  rw [diff]
  calc |∑ j, (f (angleRow (a j) t)-f (angleRow (a j) u))|
      ≤ ∑ j, |f (angleRow (a j) t)-f (angleRow (a j) u)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (∑ k, |(a j k:ℝ)|)*r := Finset.sum_le_sum fun j _ =>
      (lip _ _).trans (row_delta (a j) t u r hb)
    _ ≤ 4*r := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right sum hr

/-- Integer padding in the original residual scale for a parameter cube of radius 2⁻¹¹². -/
def padding (c : Side) : ℤ := (4*c.df+seedDen-1)/seedDen

def padded (c : Side) : Side :=
  { c with f := fun i => ⟨(c.f i).lo-padding c,(c.f i).hi+padding c⟩,
           bNum := 1, bDen := 2*c.epsDen }

def paddingOK (c : Side) : Bool := decide (0<c.df ∧ 4*c.df ≤ padding c*seedDen)

theorem roots_for_nearby_seeds (c : Side) (u : Fin 4 → ℝ) (p : Space)
    (hp : paddingOK c = true) (hc : (padded c).check = true)
    (hf : ∀ i, (c.f i).Contains (c.df * equations u p i))
    (hj : ∀ z ∈ closedBall p c.ε, ∀ i j, (c.j i j).Contains (c.dj*derivativeEntries z i j))
    (t : Fin 4 → ℝ) (ht : ∀ k, |t k-u k| ≤ seedRadius) :
    ∃! z, z ∈ closedBall p c.ε ∧ equations t z=0 := by
  simp only [paddingOK,decide_eq_true_eq] at hp
  have den : 0 < (seedDen:ℝ) := by unfold seedDen; positivity
  have dp : 0 ≤ (c.df:ℝ) := by exact_mod_cast hp.1.le
  have cross : (4:ℝ)*c.df ≤ (padding c:ℝ)*seedDen := by exact_mod_cast hp.2
  have budget : (c.df:ℝ)*(4*seedRadius) ≤ (padding c:ℝ) := by
    rw [show (c.df:ℝ)*(4*seedRadius) = (4*c.df)/(seedDen:ℝ) by unfold seedRadius; ring]
    exact (div_le_iff₀ den).mpr cross
  apply unique_zero_of_side_intervals (padded c) hc t p _ hj
  intro i
  obtain ⟨l,u'⟩ := hf i
  have d := equations_seed_delta t u p seedRadius (one_div_nonneg.mpr den.le) ht i
  have bound : |(c.df:ℝ)*(equations t p i-equations u p i)| ≤ (padding c:ℝ) := by
    rw [abs_mul,abs_of_nonneg dp]
    exact (mul_le_mul_of_nonneg_left d dp).trans budget
  rw [mul_sub] at bound
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  change (((c.f i).lo-padding c:ℤ):ℝ) ≤ (c.df:ℝ)*equations t p i ∧
    (c.df:ℝ)*equations t p i ≤ (((c.f i).hi+padding c:ℤ):ℝ)
  push_cast
  exact ⟨by linarith only [l,lo], by linarith only [u',hi]⟩

/-- The vertical source uses the transposed interior seed block. -/
def transposeSeed {R : Type*} (t : Fin 4 → R) : Fin 4 → R := ![t 0,t 2,t 1,t 3]

namespace Seed0

open QatlibOpenQuestions.MUB6.SeedAtlas.Center.Seed0
open QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Seed0
open QatlibOpenQuestions.MUB6.SeedAtlas.Orientation.Seed0

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Both exact side equations persist on a nonzero four-dimensional neighbourhood of
the published seed. The enclosing phase boxes and the source orientation signs persist. -/
theorem nearby_oriented_roots (t : Fin 4 → ℝ)
    (ht : t ∈ closedBall (rationalPoint horizontalTheta) seedRadius) :
    (∃! z, z ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧ equations t z=0 ∧
      (sideMatrix (phase z)).det ≠ 0 ∧ 0 < (signature (sideMatrix (phase z))).im) ∧
    (∃! z, z ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧ equations (transposeSeed t) z=0 ∧
      ((sideMatrix (phase z)).transpose).det ≠ 0 ∧ (signature (sideMatrix (phase z))).im < 0) := by
  have hnorm : ‖t-rationalPoint horizontalTheta‖ ≤ seedRadius := by simpa only [mem_closedBall,dist_eq_norm] using ht
  have hcoord (k : Fin 4) : |t k-rationalPoint horizontalTheta k| ≤ seedRadius :=
    (norm_le_pi_norm (t-rationalPoint horizontalTheta) k).trans hnorm
  have tr : verticalTheta = transposeSeed horizontalTheta := by
    funext k
    have h : ∀ k, verticalTheta k = transposeSeed horizontalTheta k := by decide +kernel
    exact h k
  have vcoord (k : Fin 4) : |transposeSeed t k-rationalPoint verticalTheta k| ≤ seedRadius := by
    rw [tr]
    fin_cases k <;> first | exact hcoord 0 | exact hcoord 1 | exact hcoord 2 | exact hcoord 3
  constructor
  · obtain ⟨z,⟨hz,eq⟩,hu⟩ := roots_for_nearby_seeds horizontal _ _ (by decide +kernel)
      (by decide +kernel) horizontal_residual horizontal_tube t hcoord
    exact ⟨z,⟨hz,eq,horizontal_orientation z hz⟩,fun w hw => hu w ⟨hw.1,hw.2.1⟩⟩
  · obtain ⟨z,⟨hz,eq⟩,hu⟩ := roots_for_nearby_seeds vertical _ _ (by decide +kernel)
      (by decide +kernel) vertical_residual vertical_tube (transposeSeed t) vcoord
    exact ⟨z,⟨hz,eq,vertical_completion_block_nonsingular z hz,(vertical_orientation z hz).2⟩,
      fun w hw => hu w ⟨hw.1,hw.2.1⟩⟩

end Seed0
end QatlibOpenQuestions.MUB6.SeedAtlas.Neighborhood
