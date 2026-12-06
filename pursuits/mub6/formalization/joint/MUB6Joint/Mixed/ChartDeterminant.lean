import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Cast.Order
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier

/-- A dyadic chart is nonsingular when its denominator and integer determinant are nonzero. -/
theorem chart_det_ne {a : Matrix (Fin 4) (Fin 4) ℚ} {z : Matrix (Fin 4) (Fin 4) ℤ} {s : ℚ}
    (e : a = s • z.map (Int.castRingHom ℚ)) (hs : s ≠ 0) (hz : z.det ≠ 0) : a.det ≠ 0 := by
  rw [e, Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ hs) ?_
  change ((Int.castRingHom ℚ).mapMatrix z).det ≠ 0
  rw [← RingHom.map_det]
  change (z.det : ℚ) ≠ 0
  exact_mod_cast hz

#print axioms chart_det_ne
run_cmd do
  for ax in ← Lean.collectAxioms ``chart_det_ne do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier
