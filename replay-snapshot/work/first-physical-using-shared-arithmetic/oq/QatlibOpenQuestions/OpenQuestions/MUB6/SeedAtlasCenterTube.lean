module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterResidual
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedSideIntervals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Jacobian enclosures on both complete seed-zero side tubes
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Trig

open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas.Center
open Metric

private theorem trig_perturb (x h r : ℝ) (hh : |h| ≤ r) :
    |Real.sin (x+h)-Real.sin x| ≤ |Real.cos x| * r+r^2/2 ∧
    |Real.cos (x+h)-Real.cos x| ≤ |Real.sin x| * r+r^2/2 := by
  have hsin := Real.abs_sin_le_abs (x:=h) |>.trans hh
  have hcos : |Real.cos h-1| ≤ r^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one h))]
    have sqh : h^2 ≤ r^2 := (sq_le_sq).mpr (by simpa [abs_of_nonneg ((abs_nonneg h).trans hh)] using hh)
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=h),sqh]
  constructor
  · rw [Real.sin_add]
    calc |Real.sin x*Real.cos h+Real.cos x*Real.sin h-Real.sin x|
        = |Real.sin x*(Real.cos h-1)+Real.cos x*Real.sin h| := by congr 1; ring
      _ ≤ |Real.sin x| * |Real.cos h-1| + |Real.cos x| * |Real.sin h| := by
        simpa [abs_mul] using abs_add_le (Real.sin x*(Real.cos h-1)) (Real.cos x*Real.sin h)
      _ ≤ 1*(r^2/2) + |Real.cos x| * r := add_le_add
        (mul_le_mul (Real.abs_sin_le_one x) hcos (abs_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_left hsin (abs_nonneg _))
      _ = _ := by ring
  · rw [Real.cos_add]
    calc |Real.cos x*Real.cos h-Real.sin x*Real.sin h-Real.cos x|
        = |Real.cos x*(Real.cos h-1)-Real.sin x*Real.sin h| := by congr 1; ring
      _ ≤ |Real.cos x| * |Real.cos h-1| + |Real.sin x| * |Real.sin h| := by
        simpa [abs_mul] using abs_sub (Real.cos x*(Real.cos h-1)) (Real.sin x*Real.sin h)
      _ ≤ 1*(r^2/2) + |Real.sin x| * r := add_le_add
        (mul_le_mul (Real.abs_cos_le_one x) hcos (abs_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_left hsin (abs_nonneg _))
      _ = _ := by ring

def radiusQ (c : Side) : ℚ := 1/(c.epsDen:ℚ)

def angleRadius (a : Fin 6 → ℤ) (c : Side) : ℚ :=
  (∑ j, (|a j|:ℚ))*radiusQ c

private theorem angle_tube (c : Side) (a : Fin 6 → ℤ) (p : Fin 6 → ℚ) (z : Space)
    (hz : z ∈ closedBall (rationalPoint p) c.ε) :
    |angleRow a z - (angleQ a p : ℝ)| ≤ (angleRadius a c : ℝ) := by
  have hnorm : ‖z-rationalPoint p‖ ≤ c.ε := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have heq : angleRow a z-(angleQ a p:ℝ) = ∑ j, (a j : ℝ)*(z j-(p j:ℝ)) := by
    simp [angleRow,angleQ,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
  rw [heq]
  calc |∑ j, (a j:ℝ)*(z j-(p j:ℝ))| ≤ ∑ j, |(a j:ℝ)*(z j-(p j:ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(a j:ℝ)| * c.ε := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (norm_le_pi_norm (z-rationalPoint p) j).trans hnorm
    _ = _ := by simp [angleRadius,radiusQ,Side.ε,Finset.sum_mul]

def derivativeQ (i : Fin 6) (w : Checked) : ℚ :=
  if i.val<3 then -w.val.endpoint.S D else w.val.endpoint.C D

def variation (i : Fin 6) (w : Checked) (r : ℚ) : ℚ :=
  error+(|partQ i w|+error)*r+r^2/2

private theorem derivative_tube (i : Fin 6) (w : Checked) (x : ℝ) (r : ℚ)
    (hh : |x-(w.val.angle:ℝ)| ≤ (r:ℝ)) :
    |(if i.val<3 then -Real.sin x else Real.cos x)-(derivativeQ i w:ℝ)| ≤ (variation i w r:ℝ) := by
  have p := trig_perturb (w.val.angle:ℝ) (x-(w.val.angle:ℝ)) (r:ℝ) hh
  rw [show (w.val.angle:ℝ)+(x-(w.val.angle:ℝ)) = x by ring] at p
  obtain ⟨c,s⟩ := w.val.sound w.property
  have rp := (abs_nonneg _).trans hh
  have ca : |Real.cos (w.val.angle:ℝ)| ≤ |(w.val.endpoint.C D:ℝ)| + (error:ℝ) := by
    have h := abs_sub_abs_le_abs_sub (Real.cos (w.val.angle:ℝ)) (w.val.endpoint.C D:ℝ)
    linarith
  have sa : |Real.sin (w.val.angle:ℝ)| ≤ |(w.val.endpoint.S D:ℝ)| + (error:ℝ) := by
    have h := abs_sub_abs_le_abs_sub (Real.sin (w.val.angle:ℝ)) (w.val.endpoint.S D:ℝ)
    linarith
  by_cases hi : i.val<3
  · simp only [hi,ite_true,derivativeQ,partQ,variation,Rat.cast_add,Rat.cast_neg,Rat.cast_mul,
      Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,neg_sub_neg,abs_sub_comm]
    have ht := abs_sub_le (Real.sin x) (Real.sin (w.val.angle:ℝ)) (w.val.endpoint.S D:ℝ)
    linarith only [ht,p.1,s,mul_le_mul_of_nonneg_right ca rp]
  · simp only [hi,ite_false,derivativeQ,partQ,variation,Rat.cast_add,Rat.cast_mul,
      Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow]
    have ht := abs_sub_le (Real.cos x) (Real.cos (w.val.angle:ℝ)) (w.val.endpoint.C D:ℝ)
    linarith only [ht,p.2,c,mul_le_mul_of_nonneg_right sa rp]

def jacCenter (s : AngleTable) (i j : Fin 6) : ℚ :=
  ∑ k, derivativeQ i (s (rowId i) k) * (sideExponents (rowId i) k j:ℚ)

def jacRadius (c : Side) (s : AngleTable) (i j : Fin 6) : ℚ :=
  ∑ k, variation i (s (rowId i) k) (angleRadius (sideExponents (rowId i) k) c) *
    (|sideExponents (rowId i) k j|:ℚ)

def fitsTube (c : Side) (s : AngleTable) : Bool := decide
  (0<c.dj ∧ ∀ i j, ((c.j i j).lo:ℚ) ≤ (c.dj:ℚ)*(jacCenter s i j-jacRadius c s i j) ∧
    (c.dj:ℚ)*(jacCenter s i j+jacRadius c s i j) ≤ ((c.j i j).hi:ℚ))

/-- The Jacobian of the real phase equations stays in every recorded entry interval
for every point of the closed sup-norm tube. -/
theorem tube_contains (c : Side) (p : Fin 6 → ℚ) (s : AngleTable)
    (hs : anglesMatch s sideExponents p = true) (hf : fitsTube c s = true)
    (z : Space) (hz : z ∈ closedBall (rationalPoint p) c.ε) (i j : Fin 6) :
    (c.j i j).Contains (c.dj*derivativeEntries z i j) := by
  simp only [anglesMatch,decide_eq_true_eq] at hs
  simp only [fitsTube,decide_eq_true_eq] at hf
  let a (k : Fin 3) := sideExponents (rowId i) k
  let w (k : Fin 3) := s (rowId i) k
  let val (k : Fin 3) := if i.val<3 then -Real.sin (angleRow (a k) z) else Real.cos (angleRow (a k) z)
  have hb (k : Fin 3) : |val k - (derivativeQ i (w k):ℝ)| ≤
      (variation i (w k) (angleRadius (a k) c):ℝ) := by
    apply derivative_tube
    rw [show (w k).val.angle = angleQ (a k) p from hs _ _]
    exact angle_tube c _ p z hz
  have e : derivativeEntries z i j - (jacCenter s i j:ℝ) =
      ∑ k, (val k-(derivativeQ i (w k):ℝ))*(a k j:ℝ) := by
    rw [derivativeEntries_apply]
    simp [val,a,w,jacCenter,sub_mul,Finset.sum_sub_distrib,rowId,pairIndex]
  have bound : |derivativeEntries z i j-(jacCenter s i j:ℝ)| ≤ (jacRadius c s i j:ℝ) := by
    rw [e]; apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold jacRadius; push_cast
    apply Finset.sum_le_sum; intro k _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb k) (abs_nonneg _)
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  have hp : (0:ℝ)≤c.dj := by exact_mod_cast hf.1.le
  obtain ⟨l,u⟩ := hf.2 i j
  have l' := (Rat.cast_le (K:=ℝ)).mpr l
  have u' := (Rat.cast_le (K:=ℝ)).mpr u
  push_cast at l' u'
  exact ⟨l'.trans (mul_le_mul_of_nonneg_left (by linarith only [lo]) hp),
    (mul_le_mul_of_nonneg_left (by linarith only [hi]) hp).trans u'⟩

namespace Seed0
open QatlibOpenQuestions.MUB6.SeedAtlas.Center.Seed0

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem horizontal_tube (z : Space) (hz : z ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (i j : Fin 6) : (horizontal.j i j).Contains (horizontal.dj * derivativeEntries z i j) :=
  tube_contains _ _ horizontalSide (by decide +kernel) (by decide +kernel) z hz i j

theorem vertical_tube (z : Space) (hz : z ∈ closedBall (rationalPoint verticalCenter) vertical.ε)
    (i j : Fin 6) : (vertical.j i j).Contains (vertical.dj * derivativeEntries z i j) :=
  tube_contains _ _ verticalSide (by decide +kernel) (by decide +kernel) z hz i j

/-- Both published center boxes contain their own unique genuine side-equation zero. -/
theorem center_sides_have_unique_zero (v : Bool) :
    let c := if v then vertical else horizontal
    let θ := rationalPoint (if v then verticalTheta else horizontalTheta)
    let p := rationalPoint (if v then verticalCenter else horizontalCenter)
    ∃! z, z ∈ closedBall p c.ε ∧ equations θ z = 0 := by
  cases v
  · exact seed_zero_side false horizontal_residual horizontal_tube
  · exact seed_zero_side true vertical_residual vertical_tube

end Seed0
end QatlibOpenQuestions.MUB6.SeedAtlas.Trig
