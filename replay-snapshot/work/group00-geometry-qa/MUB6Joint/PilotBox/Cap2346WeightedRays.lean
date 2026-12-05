import MUB6Joint.PilotBox.Cap2346WeightedJets
import MUB6Joint.PilotBox.QuadraticRayJacobian
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace MUB6Joint.PilotBox.Cap2346WeightedRays
open Matrix Set
open QatlibOpenQuestions.MUB6.SeedAtlas
open Cap2346Output (normal_output gram_output)
open Cap2346WeightedJets (leftProjection)
open CornerOutputMatrix (action)
open ExactCenterGram (pack pack_length)
open GramVariation (Phase delta mixed tailEnergy)
open HigherJets (fifth_formula project rotate stepWeights step_norm tailNorm)
open HessianWeights (flat_energy)
open MatchedPhaseError (flatten)
open ProjectedPredictor (Coefficients projected)
open QuadraticRayJacobian (normalWeight third_formula)

private theorem tail_nonneg (vs : List Phase) : 0 ≤ tailNorm vs := by
  induction vs with
  | nil => simp [tailNorm]
  | cons a l hl => exact mul_nonneg (norm_nonneg (flatten a)) hl

private theorem tail_squared (vs : List Phase) : (tailNorm vs)^2 = tailEnergy vs := by
  induction vs with
  | nil => simp [tailNorm, tailEnergy]
  | cons a l hl => rw [tailNorm, tailEnergy, mul_pow, flat_energy, hl]

private theorem packed_action (f : StoredJacobian.P → ℂ) :
    action normal_output (project leftProjection f) = action gram_output (WithLp.toLp 2 (pack f)) := by
  have h : project leftProjection f = action leftProjection (WithLp.toLp 2 (pack f)) := by
    apply PiLp.ext
    intro i
    rfl
  rw [h]
  exact Cap2346Output.projected_action _

/-- Apply the exact target Gram readout to any bounded-weight physical mixed derivative. -/
theorem mixed_bound (z : Coefficients) (unit : ∀ i k, ‖z i k‖ ≤ 1)
    (a b : Phase) (tail : List Phase) (c : ℝ) (c0 : 0 ≤ c)
    (bound : 12 * (2 : ℝ)^tail.length ≤ c^2) :
    ‖action normal_output (project leftProjection (mixed z a b tail))‖ ≤
      677 * c * ‖flatten a‖ * ‖flatten b‖ * tailNorm tail := by
  let f := mixed z a b tail
  let x := WithLp.toLp 2 (pack f)
  have packed : ‖x‖ = Real.sqrt (∑ p, ‖f p‖^2) := by
    rw [← pack_length]
    change ‖x‖ = Real.sqrt (∑ i, (x i)^2)
    rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  have bnd : ‖x‖ ≤ c * ‖flatten a‖ * ‖flatten b‖ * tailNorm tail := by
    rw [packed]
    have tail0 := tail_nonneg tail
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      mul_pow, mul_pow, mul_pow, flat_energy, flat_energy, tail_squared]
    have entry := GramVariation.mixed_bound z 1 zero_le_one unit a b tail
    simp only [one_pow, mul_one] at entry
    refine entry.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right bound (GramVariation.energy_nonneg a))
      (GramVariation.energy_nonneg b)) (by rw [← tail_squared]; positivity)
  rw [packed_action]
  exact (Cap2346GramFactor.norm_le x).trans
    ((mul_le_mul_of_nonneg_left bnd (by norm_num : (0 : ℝ) ≤ 677)).trans_eq (by ring))

private theorem speed (a b : Phase) (u q r : ℝ)
    (ha : ‖flatten a‖ ≤ u) (hb : ‖flatten b‖ ≤ q) (t : ℝ) (ht : t ∈ Icc 0 r) :
    ‖flatten (a+t • b)‖ ≤ u+r*q := by
  rw [map_add, map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact add_le_add ha (mul_le_mul ht.2 hb (norm_nonneg _) (ht.1.trans ht.2))

/-- Fifth residual derivative along the actual quadratic phase ray, measured in the target chart. -/
theorem fifth (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1)
    (a b : Phase) (u q r : ℝ)
    (ha : ‖flatten a‖ ≤ u) (hb : ‖flatten b‖ ≤ q) (t : ℝ) (ht : t ∈ Icc 0 r) :
    let s := u+r*q
    ‖action normal_output (projected leftProjection z (delta a) (delta b) 5 t)‖ ≤
      677 * (70*s^3*q + 10*s^5 + 75*q^2*s) := by
  let s := u+r*q
  let v := a+t • b
  let p := stepWeights z a b t
  have hv : ‖flatten v‖ ≤ s := speed a b u q r ha hb t ht
  have hq : 0 ≤ q := (norm_nonneg _).trans hb
  have hs : 0 ≤ s := (norm_nonneg _).trans hv
  have hp (i k) : ‖p i k‖ ≤ 1 := step_norm z hz a b t i k
  have hr (i k) : ‖rotate p i k‖ ≤ 1 := by simpa [rotate, norm_mul] using hp i k
  have first : ‖action normal_output (project leftProjection (mixed p v v [v,b]))‖ ≤ 677*7*s^3*q := by
    refine (mixed_bound p hp v v [v,b] 7 (by norm_num) (by norm_num)).trans ?_
    simp only [tailNorm, mul_one]
    calc
      _ = 677*7*‖flatten v‖^3*‖flatten b‖ := by ring
      _ ≤ _ := by gcongr
  have pure : ‖action normal_output (project leftProjection (mixed (rotate p) v v [v,v,v]))‖ ≤ 677*10*s^5 := by
    refine (mixed_bound (rotate p) hr v v [v,v,v] 10 (by norm_num) (by norm_num)).trans ?_
    simp only [tailNorm, mul_one]
    calc
      _ = 677*10*‖flatten v‖^5 := by ring
      _ ≤ _ := by gcongr
  have cross : ‖action normal_output (project leftProjection (mixed (rotate p) b b [v]))‖ ≤ 677*5*q^2*s := by
    refine (mixed_bound (rotate p) hr b b [v] 5 (by norm_num) (by norm_num)).trans ?_
    simp only [tailNorm, mul_one]
    calc
      _ = 677*5*‖flatten b‖^2*‖flatten v‖ := by ring
      _ ≤ _ := by gcongr
  rw [fifth_formula]
  change ‖action normal_output ((10:ℝ) • project leftProjection (mixed p v v [v,b]) +
      project leftProjection (mixed (rotate p) v v [v,v,v]) -
      (15:ℝ) • project leftProjection (mixed (rotate p) b b [v]))‖ ≤ _
  simp only [map_sub, map_add, map_smul]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 15)]
  calc
    _ ≤ 10*(677*7*s^3*q) + 677*10*s^5 + 15*(677*5*q^2*s) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left first (by norm_num)) pure)
        (mul_le_mul_of_nonneg_left cross (by norm_num))
    _ = _ := by ring

/-- Third derivative of the normal action on the same quadratic ray and target readout. -/
theorem normal_third (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1)
    (a b d : Phase) (u q c r : ℝ)
    (ha : ‖flatten a‖ ≤ u) (hb : ‖flatten b‖ ≤ q) (hd : ‖flatten d‖ ≤ c)
    (t : ℝ) (ht : t ∈ Icc 0 r) :
    let s := u+r*q
    ‖action normal_output (projected leftProjection (normalWeight z d) (delta a) (delta b) 3 t)‖ ≤
      677*c*(7*s^3+15*s*q) := by
  let s := u+r*q
  let v := a+t • b
  let p := stepWeights z a b t
  have hv : ‖flatten v‖ ≤ s := speed a b u q r ha hb t ht
  have hq : 0 ≤ q := (norm_nonneg _).trans hb
  have hs : 0 ≤ s := (norm_nonneg _).trans hv
  have hp (i k) : ‖p i k‖ ≤ 1 := step_norm z hz a b t i k
  have hr (i k) : ‖rotate p i k‖ ≤ 1 := by simpa [rotate, norm_mul] using hp i k
  have first : ‖action normal_output (project leftProjection (mixed p v v [v,d]))‖ ≤ 677*7*s^3*c := by
    refine (mixed_bound p hp v v [v,d] 7 (by norm_num) (by norm_num)).trans ?_
    simp only [tailNorm, mul_one]
    calc
      _ = 677*7*‖flatten v‖^3*‖flatten d‖ := by ring
      _ ≤ _ := by gcongr
  have second : ‖action normal_output (project leftProjection (mixed (rotate p) v b [d]))‖ ≤ 677*5*s*q*c := by
    refine (mixed_bound (rotate p) hr v b [d] 5 (by norm_num) (by norm_num)).trans ?_
    simp only [tailNorm, mul_one]
    gcongr
  rw [third_formula]
  change ‖action normal_output (project leftProjection (mixed p v v [v,d]) -
      (3:ℝ) • project leftProjection (mixed (rotate p) v b [d]))‖ ≤ _
  simp only [map_sub, map_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  exact (add_le_add first (mul_le_mul_of_nonneg_left second (by norm_num))).trans_eq (by ring)

#print axioms fifth
#print axioms normal_third
run_cmd do
  for decl in #[``mixed_bound, ``fifth, ``normal_third] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346WeightedRays
