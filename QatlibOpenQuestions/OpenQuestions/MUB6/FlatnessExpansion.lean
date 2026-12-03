module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace QatlibDev.OpenQuestions.MUB6

/-- The exact entrywise flatness equation used by the Stage A directional
certificate: expanding `D + J + R` separates the linear terms from the
nonnegative quadratic displacement term. -/
theorem flatness_expansion (D J R : ℂ)
    (hFlat : Complex.normSq (D + J + R) = 1) :
    (Complex.normSq D - 1) / 2 + (star D * J).re +
      (star D * R).re + Complex.normSq (J + R) / 2 = 0 := by
  calc
    (Complex.normSq D - 1) / 2 + (star D * J).re +
        (star D * R).re + Complex.normSq (J + R) / 2 =
        (Complex.normSq (D + J + R) - 1) / 2 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    _ = 0 := by
      rw [hFlat]
      ring

end QatlibDev.OpenQuestions.MUB6
