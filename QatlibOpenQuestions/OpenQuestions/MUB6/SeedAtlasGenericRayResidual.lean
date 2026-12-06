module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorRemainder
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.GCongr
import Lean.Util.CollectAxioms

open Set
set_option autoImplicit false
set_option warningAsError true
@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PredictorRemainder

theorem fifth_order_bound_closedBall
    {M E : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : M → E) (f : M → Fin 6 → ℝ → E) (r a b c : ℝ)
    (deriv : ∀ u, ‖u‖ = 1 → ∀ (i : Fin 5) t, t ∈ Icc 0 r →
      HasDerivAt (f u i.castSucc) (f u i.succ t) t)
    (h0 : ∀ u, ‖u‖ = 1 → f u 0 0 = 0)
    (h1 : ∀ u, ‖u‖ = 1 → f u 1 0 = 0)
    (h2 : ∀ u, ‖u‖ = 1 → f u 2 0 = 0)
    (h3 : ∀ u, ‖u‖ = 1 → ‖f u 3 0‖ ≤ a)
    (h4 : ∀ u, ‖u‖ = 1 → ‖f u 4 0‖ ≤ b)
    (h5 : ∀ u, ‖u‖ = 1 → ∀ t ∈ Icc 0 r, ‖f u 5 t‖ ≤ c)
    (radial : ∀ u, ‖u‖ = 1 → ∀ t ∈ Icc 0 r, F (t • u) = f u 0 t)
    (hF0 : F 0 = 0) :
    ∀ p ∈ Metric.closedBall (0 : M) r,
      ‖F p‖ ≤ a * ‖p‖ ^ 3 / 6 + b * ‖p‖ ^ 4 / 24 + c * ‖p‖ ^ 5 / 120 := by
  intro p hp
  by_cases hp0 : p = 0
  · subst p
    simp [hF0]
  have hpr : ‖p‖ ∈ Icc 0 r := ⟨norm_nonneg _, by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp⟩
  have hu : ‖NormedSpace.normalize p‖ = 1 := NormedSpace.norm_normalize hp0
  have bound : ‖f (NormedSpace.normalize p) 0 ‖p‖‖ ≤
      a * ‖p‖ ^ 3 / 6 + b * ‖p‖ ^ 4 / 24 + c * ‖p‖ ^ 5 / 120 :=
    fifth_order_bound (f (NormedSpace.normalize p)) r a b c
      (fun i t ht => deriv _ hu i t ht) (h0 _ hu) (h1 _ hu) (h2 _ hu)
      (h3 _ hu) (h4 _ hu) (fun t ht => h5 _ hu t ht) ‖p‖ hpr
  calc
    ‖F p‖ = ‖F (‖p‖ • NormedSpace.normalize p)‖ := by
      rw [NormedSpace.norm_smul_normalize]
    _ = ‖f (NormedSpace.normalize p) 0 ‖p‖‖ := by rw [radial _ hu _ hpr]
    _ ≤ _ := bound

theorem fifth_order_uniform_closedBall
    {M E : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : M → E) (f : M → Fin 6 → ℝ → E) (r a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (deriv : ∀ u, ‖u‖ = 1 → ∀ (i : Fin 5) t, t ∈ Icc 0 r →
      HasDerivAt (f u i.castSucc) (f u i.succ t) t)
    (h0 : ∀ u, ‖u‖ = 1 → f u 0 0 = 0)
    (h1 : ∀ u, ‖u‖ = 1 → f u 1 0 = 0)
    (h2 : ∀ u, ‖u‖ = 1 → f u 2 0 = 0)
    (h3 : ∀ u, ‖u‖ = 1 → ‖f u 3 0‖ ≤ a)
    (h4 : ∀ u, ‖u‖ = 1 → ‖f u 4 0‖ ≤ b)
    (h5 : ∀ u, ‖u‖ = 1 → ∀ t ∈ Icc 0 r, ‖f u 5 t‖ ≤ c)
    (radial : ∀ u, ‖u‖ = 1 → ∀ t ∈ Icc 0 r, F (t • u) = f u 0 t)
    (hF0 : F 0 = 0) :
    ∀ p ∈ Metric.closedBall (0 : M) r,
      ‖F p‖ ≤ a * r ^ 3 / 6 + b * r ^ 4 / 24 + c * r ^ 5 / 120 := by
  intro p hp
  have hn : ‖p‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hp
  exact (fifth_order_bound_closedBall F f r a b c deriv h0 h1 h2 h3 h4 h5 radial hF0 p hp).trans (by gcongr)

#print axioms fifth_order_uniform_closedBall
run_cmd do
  for n in [``fifth_order_bound_closedBall,``fifth_order_uniform_closedBall] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.PredictorRemainder
