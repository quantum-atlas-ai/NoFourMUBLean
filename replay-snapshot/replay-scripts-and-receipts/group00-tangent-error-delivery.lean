import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TangentError

/-- A strict left-inverse defect lets one cancel any projected residual in finite dimension. -/
theorem solve_projected {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (a : E →ₗ[ℝ] F) (b : F →ₗ[ℝ] E) (r : F)
    (defect : ∀ v : E, ‖v - b (a v)‖ ≤ ‖v‖ / 2048) :
    ∃ v : E, b (a v) = -b r := by
  have injective : Function.Injective (b.comp a) := by
    apply LinearMap.ker_eq_bot.mp
    ext v
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mem_bot]
    constructor
    · intro hz
      have h := defect v
      rw [hz, sub_zero] at h
      exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
    · rintro rfl
      simp
  exact LinearMap.surjective_of_injective injective (-b r)

/-- A left approximate inverse bounds the normal displacement by the Gram derivative residual. -/
theorem normal_le {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (a : E → F) (b : F → E) (v : E)
    (defect : ‖v - b (a v)‖ ≤ ‖v‖ / 2048)
    (projected : ‖b (a v)‖ ≤ 16 * ((1 : ℝ) / 1048576)) :
    ‖v‖ ≤ (16 * ((1 : ℝ) / 1048576)) / (1 - 1 / 2048) := by
  have h : ‖v‖ ≤ ‖v - b (a v)‖ + ‖b (a v)‖ := by
    calc
      ‖v‖ = ‖v - b (a v) + b (a v)‖ := congrArg norm (sub_add_cancel v (b (a v))).symm
      _ ≤ _ := norm_add_le _ _
  norm_num at *
  linarith

/-- The Group00 bounds give a discrepancy between the actual and stored tangent frames. -/
theorem frame_le {E F G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [SeminormedAddCommGroup G] (a : E → F) (b : F → E) (v : E) (actual fixed stored : G)
    (defect : ‖v - b (a v)‖ ≤ ‖v‖ / 2048)
    (projected : ‖b (a v)‖ ≤ 16 * ((1 : ℝ) / 1048576))
    (lift : ‖actual - fixed‖ ≤ (1 + (1 : ℝ) / 10000000000) * ‖v‖)
    (adjusted : ‖fixed - stored‖ ≤ (1 : ℝ) / 1073741824) :
    ‖actual - stored‖ ≤ (1 : ℝ) / 32768 := by
  have bound := normal_le a b v defect projected
  have h : ‖actual - stored‖ ≤ ‖actual - fixed‖ + ‖fixed - stored‖ := norm_sub_le _ _ _
  norm_num at *
  linarith

#print axioms solve_projected
#print axioms normal_le
#print axioms frame_le
run_cmd do
  for nm in [``solve_projected, ``normal_le, ``frame_le] do
    for ax in ← Lean.collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TangentError
