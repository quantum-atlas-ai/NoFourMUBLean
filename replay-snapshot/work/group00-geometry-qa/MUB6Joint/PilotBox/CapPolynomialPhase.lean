import MUB6Joint.PilotBox.CapBoxQuadratic
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedPhaseError
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000

namespace MUB6Joint.PilotBox.CapPolynomialPhase
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (Phase)
open MatchedChart (Directions4 Hessian4 chart chart_add)
open MatchedPhaseError (tangent quadratic)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal)
open NormalBasis (normalCombination)
open CapBoxQuadratic (eval monomial)
open scoped BigOperators

/-- One released scalar phase readout for each target coordinate. -/
abbrev Readout := Phase →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)

/-- The constant term includes the signed winding and the target chart center. -/
noncomputable def constant (A : Readout) (P : Phase) (offset : EuclideanSpace ℝ (Fin 4))
    (i : Fin 4) : ℝ := (A P + offset) i

/-- The tangent coefficients on the unit source sphere. -/
noncomputable def linear (A : Readout) (r : ℝ) (u : Directions4) (i j : Fin 4) : ℝ :=
  r * A (u j) i

/-- Combine ordered Hessian entries to match the ten checked monomials. -/
noncomputable def combine (H : Fin 4 → Fin 4 → ℝ) (k : Fin 10) : ℝ :=
  let (j,l) := monomial k
  if j = l then H j j / 2 else (H j l + H l j) / 2

/-- The quadratic coefficients on the unit source sphere. -/
noncomputable def second (A : Readout) (r : ℝ) (h : Hessian4) (i : Fin 4) (k : Fin 10) : ℝ :=
  r^2 * combine (fun j l => A (h j l) i) k

/-- The ten scalar monomials give exactly one half of the ordered Hessian contraction. -/
theorem second_sum (H : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    (∑ k, combine H k * (x (monomial k).1 * x (monomial k).2)) =
      (1 / 2 : ℝ) * (∑ j, ∑ l, x j * x l * H j l) := by
  simp [Fin.sum_univ_succ, combine, monomial]
  ring

private theorem sum_entry {ι : Type} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i :=
  map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i) f s

/-- Applying the exact readout to the released phase predictor gives the
 polynomial in the direction coordinates of the original source cap. -/
theorem evaluate (A : Readout) (P : Phase) (offset : EuclideanSpace ℝ (Fin 4))
    (u : Directions4) (h : Hessian4) (r : ℝ) (x : Parameters) (i : Fin 4) :
    (A (chart P u h (r • x) 0) + offset) i =
      eval 1 (constant A P offset) (linear A r u) (second A r h) (fun j => x j) i := by
  have form : chart P u h (r • x) 0 =
      P + tangent u (r • x) + (1/2 : ℝ) • quadratic h (r • x) := by
    simp [chart, ProjectedGram.phaseAt, PhysicalNormalMap.coordinates, tangent, quadratic]
  rw [form]
  simp only [eval, constant, linear, second, map_add, map_smul, tangent, quadratic,
    map_sum, PiLp.add_apply, sum_entry, PiLp.smul_apply, smul_eq_mul, mul_one]
  have hl : (∑ j, r * x j * A (u j) i) = ∑ j, r * A (u j) i * x j := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hq : (∑ j, ∑ l, (r * x j * (r * x l)) * A (h j l) i) =
      r^2 * ∑ j, ∑ l, x j * x l * A (h j l) i := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hscaled :
      (∑ k, r^2 * combine (fun j l => A (h j l) i) k *
        (x (monomial k).1 * x (monomial k).2)) =
        r^2 * ((1 / 2 : ℝ) * (∑ j, ∑ l, x j * x l * A (h j l) i)) := by
    simp only [mul_assoc, ← Finset.mul_sum, second_sum]
  rw [hl, hq, hscaled]
  ring

/-- The true phase graph differs in the target coordinates by the output of the
source-center displacement and the output of the actual frozen normal correction. -/
theorem target_difference (A : Readout) (P q : Phase) (u : Directions4) (h : Hessian4)
    (p : Parameters) (z : Normal) :
    A (chart q u h p z) - A (chart P u h p 0) =
      A (q - P) + A (normalCombination fun j => z j) := by
  rw [chart_add]
  have centers : chart q u h p 0 - chart P u h p 0 = q - P := by
    change q + tangent u p + (1/2 : ℝ) • quadratic h p + _ -
      (P + tangent u p + (1/2 : ℝ) • quadratic h p + _) = q - P
    abel
  rw [map_add, ← sub_add_eq_add_sub, ← map_sub, centers]

/-- Convert the integer scale of the checker back to the unit source coordinates. -/
theorem scaled_eval (s : ℝ) (c : Fin 4 → ℝ) (l : Fin 4 → Fin 4 → ℝ)
    (h : Fin 4 → Fin 10 → ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    eval s (fun j => s * c j) (fun j k => s * l j k) (fun j k => s * h j k)
        (fun j => s * x j) i =
      s^3 * eval 1 c l h x i := by
  unfold eval
  simp only [mul_one]
  have hl : (∑ j, s * l i j * (s * x j) * s) = ∑ j, s^3 * (l i j * x j) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hq : (∑ j, s * h i j * (s * x (monomial j).1 * (s * x (monomial j).2))) =
      ∑ j, s^3 * (h i j * (x (monomial j).1 * x (monomial j).2)) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hl, hq, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

#print axioms evaluate
#print axioms target_difference
#print axioms scaled_eval
run_cmd do
  for decl in [``second_sum, ``evaluate, ``target_difference, ``scaled_eval] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CapPolynomialPhase
