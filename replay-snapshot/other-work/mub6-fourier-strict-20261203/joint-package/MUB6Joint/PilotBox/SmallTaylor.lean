import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorRemainder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.SmallTaylor
open QatlibOpenQuestions.MUB6.SeedAtlas.PredictorRemainder

private noncomputable def low {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    Fin 6 → ℝ → E := ![
  fun t => t • a + (t^2/2) • b,
  fun t => a + t • b,
  fun _ => b,
  0, 0, 0]

private theorem low_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (i : Fin 5) (t : ℝ) :
    HasDerivAt (low a b i.castSucc) (low a b i.succ t) t := by
  have curve : HasDerivAt (fun s : ℝ => s^2/2) t t := by
    convert ((hasDerivAt_id t).pow 2).div_const 2 using 1 <;> simp
  fin_cases i
  · change HasDerivAt ((fun s => s • a) + (fun s => (s^2/2) • b)) (a + t • b) t
    simpa only [id_eq, one_smul] using (((hasDerivAt_id t).smul_const a).add (curve.smul_const b))
  · simpa [low] using (((hasDerivAt_id t).smul_const b).const_add a)
  · simpa [low] using (hasDerivAt_const t b)
  · simp [low]
  · simp [low]

/-- The directed fifth-order majorant also applies when the first two jets have certified defects. -/
theorem bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin 6 → ℝ → E) (r j1 j2 j3 j4 j5 : ℝ)
    (deriv : ∀ (i : Fin 5) t, t ∈ Set.Icc 0 r → HasDerivAt (f i.castSucc) (f i.succ t) t)
    (h0 : f 0 0 = 0)
    (h1 : ‖f 1 0‖ ≤ j1) (h2 : ‖f 2 0‖ ≤ j2)
    (h3 : ‖f 3 0‖ ≤ j3) (h4 : ‖f 4 0‖ ≤ j4)
    (h5 : ∀ t ∈ Set.Icc 0 r, ‖f 5 t‖ ≤ j5)
    (t : ℝ) (ht : t ∈ Set.Icc 0 r) :
    ‖f 0 t‖ ≤ j1*t + j2*t^2/2 + j3*t^3/6 + j4*t^4/24 + j5*t^5/120 := by
  let g := fun i s => f i s - low (f 1 0) (f 2 0) i s
  have hg (i : Fin 5) (s : ℝ) (hs : s ∈ Set.Icc 0 r) :
      HasDerivAt (g i.castSucc) (g i.succ s) s :=
    (deriv i s hs).sub (low_deriv (f 1 0) (f 2 0) i s)
  have remainder := fifth_order_bound g r j3 j4 j5 hg
    (by simp [g, low, h0]) (by simp [g, low]) (by simp [g, low])
    (by simpa [g, low] using h3) (by simpa [g, low] using h4)
    (by intro s hs; simpa [g, low] using h5 s hs) t ht
  have hdiv : 0 ≤ t^2/2 := by positivity
  have restore : f 0 t = g 0 t + (t • f 1 0 + (t^2/2) • f 2 0) := by
    simp [g, low]
  rw [restore]
  calc
    _ ≤ ‖g 0 t‖ + ‖t • f 1 0 + (t^2/2) • f 2 0‖ := norm_add_le _ _
    _ ≤ ‖g 0 t‖ + (t * j1 + (t^2/2) * j2) := by
      refine add_le_add le_rfl ?_
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ht.1, abs_of_nonneg hdiv]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ht.1) (mul_le_mul_of_nonneg_left h2 hdiv)
    _ ≤ (j3*t^3/6+j4*t^4/24+j5*t^5/120) + (t * j1 + (t^2/2) * j2) :=
      add_le_add remainder le_rfl
    _ = _ := by ring

#print axioms bound
run_cmd do
  for ax in ← Lean.collectAxioms ``bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SmallTaylor
