import QatlibOpenQuestions.OpenQuestions.MUB6.FourierNormalSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.FourierSixAngle
open QatlibOpenQuestions.MUB6.FourierNormalSpectrum

/-- The real part of the sixth root at each of the six residues. -/
theorem cos_root (k : Fin 6) :
    Real.cos (Real.pi * (k.val : ℝ) / 3) = (waves 1 k : ℝ) / 2 := by
  fin_cases k
  · norm_num [waves]
  · norm_num [waves, Real.cos_pi_div_three]
  · change Real.cos (Real.pi * (2 : ℝ) / 3) = _
    rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub]
    norm_num [waves, Real.cos_pi_div_three]
  · change Real.cos (Real.pi * (3 : ℝ) / 3) = _
    rw [show Real.pi * 3 / 3 = Real.pi by ring, Real.cos_pi]
    norm_num [waves]
  · change Real.cos (Real.pi * (4 : ℝ) / 3) = _
    rw [show Real.pi * 4 / 3 = 2 * Real.pi - (Real.pi - Real.pi / 3) by ring,
      Real.cos_two_pi_sub, Real.cos_pi_sub]
    norm_num [waves, Real.cos_pi_div_three]
  · change Real.cos (Real.pi * (5 : ℝ) / 3) = _
    rw [show Real.pi * 5 / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub]
    norm_num [waves, Real.cos_pi_div_three]

/-- The sixth-root cosine for an arbitrary integral phase index, including negative indices. -/
theorem cos_period (k : ℤ) : Real.cos (Real.pi * (k : ℝ) / 3) = (cosine k : ℝ) / 2 := by
  let j : Fin 6 := ⟨(k % 6).toNat, by omega⟩
  have eq : (j.val : ℤ) = k % 6 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have packed : (k : ℝ) = (j.val : ℝ) + 6 * (((k / 6 : ℤ) : ℝ)) := by
    exact_mod_cast (show k = (j.val : ℤ) + 6 * (k / 6) by rw [eq, mul_comm (6 : ℤ), Int.emod_add_ediv_mul])
  have phase :
      Real.pi * (k : ℝ) / 3 = Real.pi * (j.val : ℝ) / 3 + ((k / 6 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [packed]
    ring
  rw [phase, Real.cos_add_int_mul_two_pi, cos_root j]
  rfl

#print axioms cos_period
run_cmd do
  for ax in ← Lean.collectAxioms ``cos_period do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.FourierSixAngle
