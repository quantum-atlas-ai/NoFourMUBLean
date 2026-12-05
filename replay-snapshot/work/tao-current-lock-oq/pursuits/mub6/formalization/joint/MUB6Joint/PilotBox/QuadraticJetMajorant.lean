import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalPredictorJets
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.QuadraticJetMajorant
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (Phase energy tailEnergy mixed mixed_bound delta)
open ProjectedPredictor (Coefficients Normal projected)
open HigherJets (project packLinear stepWeights step_norm rotate tailNorm fifth_formula)
open ExactCenterGram (pack pack_length)
open NormalGram.Seed0 (length)
open HessianWeights (flat_energy)
open MatchedPhaseError (flatten)

private theorem tail_nonneg (vs : List Phase) : 0 ≤ tailNorm vs := by
  induction vs with
  | nil => simp [tailNorm]
  | cons a l hl => exact mul_nonneg (norm_nonneg (flatten a)) hl

private theorem tail_squared (vs : List Phase) : (tailNorm vs)^2 = tailEnergy vs := by
  induction vs with
  | nil => simp [tailNorm, tailEnergy]
  | cons a l hl => rw [tailNorm, tailEnergy, mul_pow, flat_energy, hl]

/-- The same physical Gram tensor bounds apply to any certified left projection matrix. -/
theorem mixed_operator (w : Matrix (Fin 21) (Fin 30) ℝ)
    (norm_w : ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ 16 * ‖x‖)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1)
    (a b : Phase) (tail : List Phase) (c : ℝ) (hc : 0 ≤ c)
    (constant : 12 * (2 : ℝ)^tail.length ≤ c^2) :
    ‖project w (mixed z a b tail)‖ ≤ 16 * c * ‖flatten a‖ * ‖flatten b‖ * tailNorm tail := by
  let f := mixed z a b tail
  let x : EuclideanSpace ℝ (Fin 30) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 30 => ℝ)).symm (pack f)
  have norm_pack : ‖x‖ = Real.sqrt (∑ p, ‖f p‖^2) := by
    rw [← pack_length]
    change ‖x‖ = Real.sqrt (∑ i, (x i)^2)
    rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  have bnd : ‖x‖ ≤ c * ‖flatten a‖ * ‖flatten b‖ * tailNorm tail := by
    rw [norm_pack]
    have tail0 := tail_nonneg tail
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      mul_pow, mul_pow, mul_pow, flat_energy, flat_energy, tail_squared]
    have entry := mixed_bound z 1 zero_le_one hz a b tail
    simp only [one_pow, mul_one] at entry
    refine entry.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right constant (GramVariation.energy_nonneg a))
      (GramVariation.energy_nonneg b)) (by rw [← tail_squared]; positivity)
  have h := norm_w x
  change ‖project w f‖ ≤ 16 * ‖x‖ at h
  exact h.trans ((mul_le_mul_of_nonneg_left bnd (by norm_num)).trans_eq (by ring))

/-- Uniform fifth derivative of the physical quadratic ray with the same projected Gram map. -/
theorem fifth (w : Matrix (Fin 21) (Fin 30) ℝ)
    (norm_w : ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ 16 * ‖x‖)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1)
    (a b : Phase) (u q r : ℝ)
    (ha : ‖flatten a‖ ≤ u) (hb : ‖flatten b‖ ≤ q)
    (t : ℝ) (ht : t ∈ Set.Icc 0 r) :
    let s := u + r*q
    ‖projected w z (delta a) (delta b) 5 t‖ ≤
      16 * (70*s^3*q + 10*s^5 + 75*q^2*s) := by
  let s := u+r*q
  let v := a+t • b
  let p := stepWeights z a b t
  have q0 : 0 ≤ q := (norm_nonneg _).trans hb
  have r0 : 0 ≤ r := ht.1.trans ht.2
  have hv : ‖flatten v‖ ≤ s := by
    dsimp only [v]
    rw [map_add, map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact add_le_add ha (mul_le_mul ht.2 hb (norm_nonneg _) r0)
  have s_pos : 0 ≤ s := (norm_nonneg _).trans hv
  have hp (i k) : ‖p i k‖ ≤ 1 := step_norm z hz a b t i k
  have hrot (i k) : ‖rotate p i k‖ ≤ 1 := by
    simpa [rotate,norm_mul] using hp i k
  have low : ‖project w (mixed p v v [v,b])‖ ≤ 16*7*s^3*q := by
    refine (mixed_operator w norm_w p hp v v [v,b] 7 (by norm_num) (by norm_num)).trans ?_
    simp only [tailNorm, mul_one]
    calc
      _ = 16*7*‖flatten v‖^3*‖flatten b‖ := by ring
      _ ≤ _ := by gcongr
  have high : ‖project w (mixed (rotate p) v v [v,v,v])‖ ≤ 16*10*s^5 := by
    refine (mixed_operator w norm_w (rotate p) hrot v v [v,v,v] 10 (by norm_num)
      (by norm_num)).trans ?_
    simp only [tailNorm, mul_one]
    calc
      _ = 16*10*‖flatten v‖^5 := by ring
      _ ≤ _ := by gcongr
  have cross : ‖project w (mixed (rotate p) b b [v])‖ ≤ 16*5*q^2*s := by
    refine (mixed_operator w norm_w (rotate p) hrot b b [v] 5 (by norm_num)
      (by norm_num)).trans ?_
    simp only [tailNorm, mul_one]
    calc
      _ = 16*5*‖flatten b‖^2*‖flatten v‖ := by ring
      _ ≤ _ := by gcongr
  change ‖projected w z (delta a) (delta b) 5 t‖ ≤ _
  rw [fifth_formula]
  change ‖(10:ℝ) • project w (mixed p v v [v,b]) +
      project w (mixed (rotate p) v v [v,v,v]) -
      (15:ℝ) • project w (mixed (rotate p) b b [v])‖ ≤ _
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 15)]
  calc
    _ ≤ 10*(16*7*s^3*q) + 16*10*s^5 + 15*(16*5*q^2*s) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left low (by norm_num)) high)
        (mul_le_mul_of_nonneg_left cross (by norm_num))
    _ = _ := by ring

#print axioms fifth
run_cmd do
  for n in [``mixed_operator, ``fifth] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.QuadraticJetMajorant
