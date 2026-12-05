import MUB6Joint.PilotBox.Cap2346AffineResidual.Complete
import MUB6Joint.PilotBox.Cap2346AffineResidual.Direction
import MUB6Joint.PilotBox.CapPolynomialPhase
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open CapBoxRange CapBoxTree CapBoxQuadratic
open scoped BigOperators

open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)

private def tickLimit : ℤ := (9 * capFit.scale^6) / 2500

/-- On the original cap, the exact physical quadratic coefficients minus the
published affine predictor contribute at most three fiftieths in the target norm. -/
theorem norm_sq_le (c : Fin 4 → ℝ) (l : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → Fin 10 → ℝ)
    (hc : ∀ i, (capFit.constant i).Mem ((capFit.scale : ℝ) * c i))
    (hl : ∀ i j, (capFit.linear i j).Mem ((capFit.scale : ℝ) * l i j))
    (hq : ∀ i j, (capFit.quadratic i j).Mem ((capFit.scale : ℝ) * q i j))
    (x : Fin 4 → ℝ) (unit : ∑ j, x j ^ 2 = 1)
    (hit : (numerator : ℝ) ≤ (∑ j, (normal j : ℝ) * x j) * (denominator : ℝ)) :
    (∑ j, (eval 1 c l q x j) ^ 2) ≤ (3/50 : ℝ)^2 := by
  let s : ℝ := (capFit.scale : ℝ)
  let y : Fin 4 → ℝ := fun j => s * x j
  have s0 : 0 < s := by norm_num [s,capFit]
  have box : inside (![⟨-4294967296,4294967296⟩,⟨-4294967296,4294967296⟩,
                       ⟨-4294967296,4294967296⟩,⟨-4294967296,4294967296⟩] : Box) y := by
    intro j
    have sq : (x j)^2 ≤ 1 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)).trans_eq unit
    have vec : |x j| ≤ 1 :=
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by simpa only [sq_abs, one_pow] using sq)
    have a := mul_le_mul_of_nonneg_left (abs_le.mp vec).1 s0.le
    have b := mul_le_mul_of_nonneg_left (abs_le.mp vec).2 s0.le
    change -(4294967296 : ℝ) ≤ y j ∧ y j ≤ 4294967296
    have s_eq : s = 4294967296 := by norm_num [s,capFit]
    exact ⟨by simpa only [mul_neg, mul_one, y, s_eq] using a,
      by simpa only [mul_one, y, s_eq] using b⟩
  have unit_y : ∑ j, y j * y j = s*s := by
    calc
      _ = (s*s) * (∑ j, x j ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [y]; ring
      _ = s*s := by rw [unit,mul_one]
  have normal_y : (numerator : ℝ) * s ≤
      (∑ j, (normal j : ℝ) * y j) * (denominator : ℝ) := by
    have eq : (∑ j, (normal j : ℝ) * y j) = s * (∑ j, (normal j : ℝ) * x j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [y]; ring
    rw [eq,mul_assoc,mul_comm _ s]
    exact mul_le_mul_of_nonneg_left hit s0.le
  have tests_ok : check (tests capFit normal numerator denominator tickLimit) _ originalCapTree = true :=
    originalCapCheck
  have scaled := checked_cap capFit normal numerator denominator tickLimit
    (by decide +kernel) (fun i => s*c i) (fun i j => s*l i j) (fun i j => s*q i j)
    hc hl hq _ originalCapTree tests_ok y box unit_y normal_y
  have each (i : Fin 4) :
      eval s (fun j => s*c j) (fun j k => s*l j k) (fun j k => s*q j k) y i =
        s^3 * eval 1 c l q x i :=
    CapPolynomialPhase.scaled_eval s c l q x i
  change (∑ j, eval s (fun i => s*c i) (fun i k => s*l i k) (fun i k => s*q i k) y j *
      eval s (fun i => s*c i) (fun i k => s*l i k) (fun i k => s*q i k) y j) ≤ (tickLimit : ℝ) at scaled
  simp_rw [each] at scaled
  have extraction : (∑ j, (s^3 * eval 1 c l q x j) * (s^3 * eval 1 c l q x j)) =
      s^6 * (∑ j, (eval 1 c l q x j)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [extraction] at scaled
  have tick : (tickLimit : ℝ) ≤ s^6 * (3/50 : ℝ)^2 := by
    norm_num [tickLimit,s,capFit]
  exact le_of_mul_le_mul_left (scaled.trans tick) (pow_pos s0 6)

/-- The certified squared residual bound on the actual published cap at any positive radius. -/
theorem on_published_cap (c : Fin 4 → ℝ) (l : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → Fin 10 → ℝ)
    (hc : ∀ i, (capFit.constant i).Mem ((capFit.scale : ℝ) * c i))
    (hl : ∀ i j, (capFit.linear i j).Mem ((capFit.scale : ℝ) * l i j))
    (hq : ∀ i j, (capFit.quadratic i j).Mem ((capFit.scale : ℝ) * q i j))
    {r : ℝ} (hr : 0 < r) (w : Fin 4 → ℝ)
    (sphere : ∑ j, (w j)^2 = r^2) (hit : (caps 1).Hits r w) :
    (∑ j, (eval 1 c l q (fun i => w i / r) j)^2) ≤ (3/50 : ℝ)^2 := by
  obtain ⟨unit, side⟩ := normalized_direction hr w sphere hit
  exact norm_sq_le c l q hc hl hq _ unit side

#print axioms norm_sq_le
#print axioms on_published_cap
run_cmd do
  for decl in [``norm_sq_le, ``on_published_cap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
