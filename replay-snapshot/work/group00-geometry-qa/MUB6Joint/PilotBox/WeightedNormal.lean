import MUB6Joint.PilotBox.NormalTaylor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.WeightedNormal
open Set

/-- A one-sided bound on a third derivative gives the sharp cubic integral
coefficient in the norm estimate, including nonzero first and second jets. -/
theorem cubic_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g h k : ℝ → E) (r j0 j1 j2 j3 : ℝ)
    (df : ∀ t ∈ Icc 0 r, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc 0 r, HasDerivAt g (h t) t)
    (dh : ∀ t ∈ Icc 0 r, HasDerivAt h (k t) t)
    (f0 : ‖f 0‖ ≤ j0) (g0 : ‖g 0‖ ≤ j1) (h0 : ‖h 0‖ ≤ j2)
    (k_bound : ∀ t ∈ Icc 0 r, ‖k t‖ ≤ j3) (t : ℝ) (ht : t ∈ Icc 0 r) :
    ‖f t‖ ≤ j0 + j1 * t + j2 * t ^ 2 / 2 + j3 * t ^ 3 / 6 := by
  have rate (s : ℝ) (hs : s ∈ Icc 0 r) : ‖g s‖ ≤ j1 + j2 * s + j3 * s ^ 2 / 2 := by
    calc
      ‖g s‖ = ‖(g s - g 0) + g 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖g s - g 0‖ + ‖g 0‖ := norm_add_le _ _
      _ ≤ (j2 * s + j3 * s ^ 2 / 2) + j1 :=
        add_le_add (NormalTaylor.increment g h k r j2 j3 dg dh h0 k_bound s hs) g0
      _ = _ := by ring
  let barrier (s : ℝ) := j0 + j1 * s + j2 * s ^ 2 / 2 + j3 * s ^ 3 / 6
  have dBarrier (s : ℝ) : HasDerivAt barrier (j1 + j2 * s + j3 * s ^ 2 / 2) s := by
    have id := hasDerivAt_id s
    have linear := (id.const_mul j1).const_add j0
    have square := ((id.pow 2).const_mul j2).div_const 2
    have cubic := ((id.pow 3).const_mul j3).div_const 6
    convert ((linear.add square).add cubic) using 1
    · rfl
    · norm_num [id_eq]
      ring
  have wide : ∀ s ∈ Icc 0 r, ‖f s‖ ≤ barrier s := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun s hs => (df s hs).continuousAt.continuousWithinAt)
      (fun s hs => (df s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (by simpa [barrier] using f0) (fun s _ => (dBarrier s).continuousAt.continuousWithinAt)
      (fun s _ => (dBarrier s).hasDerivWithinAt) (fun s hs => rate s ⟨hs.1, hs.2.le⟩)
  exact wide t ht

/-- Along a normal ray, estimate the fixed point after applying the actual
linear output map. This retains the output-specific derivative bounds. -/
theorem fixed_bound {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : Z → Z) (C : Z →L[ℝ] E) (z : Z)
    (fixed : T z = z) (g h k : ℝ → E) (tau j0 j1 j2 j3 : ℝ)
    (df : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => C (T (s • z))) (g t) t)
    (dg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (dh : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (k t) t)
    (f0 : ‖C (T 0)‖ ≤ j0) (g0 : ‖g 0‖ ≤ j1 * tau) (h0 : ‖h 0‖ ≤ j2 * tau ^ 2)
    (k_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖k t‖ ≤ j3 * tau ^ 3) :
    ‖C z‖ ≤ j0 + j1 * tau + j2 * tau ^ 2 / 2 + j3 * tau ^ 3 / 6 := by
  have result := cubic_bound (fun s : ℝ => C (T (s • z))) g h k 1 j0
    (j1 * tau) (j2 * tau ^ 2) (j3 * tau ^ 3) df dg dh (by simpa using f0) g0 h0 k_bound
    1 (by norm_num [Set.mem_Icc])
  simpa only [one_smul, fixed, one_pow, mul_one] using result

#print axioms fixed_bound
run_cmd do
  for decl in [``cubic_bound, ``fixed_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.WeightedNormal
