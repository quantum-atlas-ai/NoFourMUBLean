module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

private theorem velocity_square_bound (x h : ℝ) (hh : 0 ≤ h) (hx : |x| ≤ h) :
    x ^ 2 ≤ h ^ 2 := by
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) hh).mpr hx

/-- The first velocity bound is uniform in the radian angle T. -/
theorem unitary_first_velocity_square_bound (x y z w T h : ℝ)
    (hh : 0 ≤ h) (hx : |x| ≤ h) (hy : |y| ≤ h)
    (hz : |z| ≤ h) (hw : |w| ≤ h) :
    2 * (x ^ 2 + y ^ 2 + z ^ 2 * Real.cos T ^ 2 +
      w ^ 2 * Real.sin T ^ 2) ≤ 6 * h ^ 2 := by
  have hx2 := velocity_square_bound x h hh hx
  have hy2 := velocity_square_bound y h hh hy
  have hz2 := velocity_square_bound z h hh hz
  have hw2 := velocity_square_bound w h hh hw
  have hzc := mul_le_mul_of_nonneg_right hz2 (sq_nonneg (Real.cos T))
  have hws := mul_le_mul_of_nonneg_right hw2 (sq_nonneg (Real.sin T))
  have htrig : Real.cos T ^ 2 + Real.sin T ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq T]
  calc
    2 * (x ^ 2 + y ^ 2 + z ^ 2 * Real.cos T ^ 2 +
        w ^ 2 * Real.sin T ^ 2) ≤
      2 * (h ^ 2 + h ^ 2 + h ^ 2 * Real.cos T ^ 2 +
        h ^ 2 * Real.sin T ^ 2) := by linarith only [hx2, hy2, hzc, hws]
    _ = 2 * (h ^ 2 + h ^ 2 + h ^ 2 * (Real.cos T ^ 2 + Real.sin T ^ 2)) := by ring
    _ = 6 * h ^ 2 := by rw [htrig]; ring

private theorem real_second_pair_bound (x y z h : ℝ)
    (hx2 : x ^ 2 ≤ h ^ 2) (hy2 : y ^ 2 ≤ h ^ 2) (hz2 : z ^ 2 ≤ h ^ 2) :
    ((x + z) ^ 2 + y ^ 2) ^ 2 + ((x - z) ^ 2 + y ^ 2) ^ 2 ≤
      26 * h ^ 4 := by
  have hsum0 : 0 ≤ x ^ 2 + z ^ 2 + y ^ 2 := by positivity
  have hsumUpper : x ^ 2 + z ^ 2 + y ^ 2 ≤ 3 * h ^ 2 := by linarith
  have hsumSq : (x ^ 2 + z ^ 2 + y ^ 2) ^ 2 ≤ (3 * h ^ 2) ^ 2 :=
    (sq_le_sq₀ hsum0 (by positivity)).mpr hsumUpper
  have hproduct : x ^ 2 * z ^ 2 ≤ h ^ 2 * h ^ 2 :=
    mul_le_mul hx2 hz2 (sq_nonneg z) (sq_nonneg h)
  calc
    ((x + z) ^ 2 + y ^ 2) ^ 2 + ((x - z) ^ 2 + y ^ 2) ^ 2 =
      2 * ((x ^ 2 + z ^ 2 + y ^ 2) ^ 2 + 4 * x ^ 2 * z ^ 2) := by ring
    _ ≤ 26 * h ^ 4 := by nlinarith only [hsumSq, hproduct]

private theorem imaginary_second_pair_bound (x y z h : ℝ)
    (hx2 : x ^ 2 ≤ h ^ 2) (hy2 : y ^ 2 ≤ h ^ 2) (hz2 : z ^ 2 ≤ h ^ 2) :
    4 * y ^ 2 * ((x + z) ^ 2 + (x - z) ^ 2) ≤ 16 * h ^ 4 := by
  have hsumUpper : x ^ 2 + z ^ 2 ≤ 2 * h ^ 2 := by linarith
  have hproduct : y ^ 2 * (x ^ 2 + z ^ 2) ≤ h ^ 2 * (2 * h ^ 2) :=
    mul_le_mul hy2 hsumUpper (by positivity) (sq_nonneg h)
  calc
    4 * y ^ 2 * ((x + z) ^ 2 + (x - z) ^ 2) =
      8 * y ^ 2 * (x ^ 2 + z ^ 2) := by ring
    _ ≤ 16 * h ^ 4 := by nlinarith only [hproduct]

/-- The second velocity bound retains both paired phase terms and both
phase-angle interaction terms, uniformly over every real radian angle T. -/
theorem unitary_second_velocity_square_bound (x y z w T h : ℝ)
    (hh : 0 ≤ h) (hx : |x| ≤ h) (hy : |y| ≤ h)
    (hz : |z| ≤ h) (hw : |w| ≤ h) :
    (((x + z) ^ 2 + y ^ 2) ^ 2 + ((x - z) ^ 2 + y ^ 2) ^ 2) *
        Real.cos T ^ 2 +
      4 * y ^ 2 * ((x + z) ^ 2 + (x - z) ^ 2) * Real.sin T ^ 2 +
      (((x + w) ^ 2 + y ^ 2) ^ 2 + ((x - w) ^ 2 + y ^ 2) ^ 2) *
        Real.sin T ^ 2 +
      4 * y ^ 2 * ((x + w) ^ 2 + (x - w) ^ 2) * Real.cos T ^ 2 ≤
      42 * h ^ 4 := by
  have hx2 := velocity_square_bound x h hh hx
  have hy2 := velocity_square_bound y h hh hy
  have hz2 := velocity_square_bound z h hh hz
  have hw2 := velocity_square_bound w h hh hw
  have hrealZ := real_second_pair_bound x y z h hx2 hy2 hz2
  have hrealW := real_second_pair_bound x y w h hx2 hy2 hw2
  have himagZ := imaginary_second_pair_bound x y z h hx2 hy2 hz2
  have himagW := imaginary_second_pair_bound x y w h hx2 hy2 hw2
  have hrealZc := mul_le_mul_of_nonneg_right hrealZ (sq_nonneg (Real.cos T))
  have hrealWs := mul_le_mul_of_nonneg_right hrealW (sq_nonneg (Real.sin T))
  have himagZs := mul_le_mul_of_nonneg_right himagZ (sq_nonneg (Real.sin T))
  have himagWc := mul_le_mul_of_nonneg_right himagW (sq_nonneg (Real.cos T))
  have htrig : Real.cos T ^ 2 + Real.sin T ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq T]
  calc
    (((x + z) ^ 2 + y ^ 2) ^ 2 + ((x - z) ^ 2 + y ^ 2) ^ 2) *
        Real.cos T ^ 2 +
      4 * y ^ 2 * ((x + z) ^ 2 + (x - z) ^ 2) * Real.sin T ^ 2 +
      (((x + w) ^ 2 + y ^ 2) ^ 2 + ((x - w) ^ 2 + y ^ 2) ^ 2) *
        Real.sin T ^ 2 +
      4 * y ^ 2 * ((x + w) ^ 2 + (x - w) ^ 2) * Real.cos T ^ 2 ≤
      26 * h ^ 4 * Real.cos T ^ 2 + 16 * h ^ 4 * Real.sin T ^ 2 +
        26 * h ^ 4 * Real.sin T ^ 2 + 16 * h ^ 4 * Real.cos T ^ 2 := by
      linarith only [hrealZc, himagZs, hrealWs, himagWc]
    _ = 42 * h ^ 4 * (Real.cos T ^ 2 + Real.sin T ^ 2) := by ring
    _ = 42 * h ^ 4 := by rw [htrig]; ring

end QatlibDev.OpenQuestions.MUB6
