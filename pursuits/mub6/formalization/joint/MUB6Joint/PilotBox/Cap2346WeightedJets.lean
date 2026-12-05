import MUB6Joint.PilotBox.Cap2346GramFactor
import MUB6Joint.PilotBox.WeightedGramJets
import MUB6Joint.PilotBox.QuadraticJetMajorant
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.Cap2346WeightedJets
open Matrix Set Polynomial
open QatlibOpenQuestions.MUB6.SeedAtlas
open Cap2346Output (normal_output gram_output projected_action)
open CornerOutputMatrix (action)
open TangentArithmetic
open GramContinuation (Phase CM gram)
open GramVariation (delta mixed mixed_bound bilinear factors)
open StoredJacobian (P)
open DirectDifference (normalLift)
open NormalBasis (normalColumn frameBound)
open MatchedChart (Directions4 Hessian4 chart)
open MatchedPhaseError (flatten)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal Coefficients projected coordinate)
open WeightedNormal (normal_coeffs normal_jet)
open HigherJets (rotate stepWeights step_norm)
open HessianWeights (flat_energy)
open ExactCenterGram (pack pack_length)

/-- The original left projection for the 2346 Gram equation. -/
noncomputable def leftProjection :=
  TangentDefect.leftMatrix TangentArithmetic.Seed2346.inverse

private theorem projection_as_action (w : Matrix (Fin 21) (Fin 30) ℝ)
    (x : Fin 30 → ℝ) :
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm (w *ᵥ x) =
      action w (WithLp.toLp 2 x) := by
  apply PiLp.ext
  intro i
  rfl

/-- The normalized target readout of the real derivative uses the exact weighted
Gram map on the same 30 coordinates. -/
theorem weighted_jet (q : Phase) (u : Directions4) (b : Hessian4)
    (p : Parameters) (z : Normal) (j : Fin 6) (t : ℝ) :
    normal_jet (action normal_output) leftProjection q u b p z j t =
      action gram_output (WithLp.toLp 2 (coordinate (normal_coeffs q u b p)
        (delta (normalLift normalColumn z)) 0 j t)) := by
  unfold normal_jet projected
  rw [projection_as_action]
  exact projected_action _

private theorem pack_norm (f : P → ℂ) :
    ‖WithLp.toLp 2 (pack f)‖ = Real.sqrt (∑ i, ‖f i‖^2) := by
  rw [← pack_length]
  change ‖WithLp.toLp 2 (pack f)‖ = Real.sqrt (∑ i, (WithLp.toLp 2 (pack f) i)^2)
  rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]

private theorem cubic_pack (v : Coefficients) (hv : ∀ i k, ‖v i k‖ ≤ 1) (a : Phase) :
    ‖WithLp.toLp 2 (pack (mixed v a a [a]))‖ ≤ 5 * ‖flatten a‖^3 := by
  rw [pack_norm]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have bound := mixed_bound v 1 zero_le_one hv a a [a]
  simp only [one_pow, mul_one, GramVariation.tailEnergy, List.length_cons, List.length_nil,
    zero_add, pow_one, ← flat_energy] at bound
  have square : (5 * ‖flatten a‖^3)^2 = (25 : ℝ) * ‖flatten a‖^2 *
      ‖flatten a‖^2 * ‖flatten a‖^2 := by ring
  rw [square]
  exact bound.trans (by gcongr; norm_num)

private theorem third_row (v : Coefficients) (a : Phase) (t : ℝ) :
    (fun i => PredictorJets.row (v i) (delta a i) (0 : Fin 6 → ℝ) 3 t) =
      mixed (fun i k => -rotate (stepWeights v a 0 t) i k) a a [a] := by
  funext i
  simp only [PredictorJets.row, mixed, bilinear]
  refine Finset.sum_congr rfl fun k _ => ?_
  have c (b : ℂ) : PredictorJets.coeff b 3 = -(C (3*b)*X)-C Complex.I*X^3 := rfl
  have zero : delta (0 : Phase) i k = 0 := by simp [delta]
  simp only [PredictorJets.term, c, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_div, add_zero, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_neg,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, rotate, stepWeights,
    factors, mul_one, zero]
  push_cast
  ring

private theorem predictor_unit (q : Phase) (u : Directions4) (b : Hessian4)
    (p : Parameters) (i : P) (k : Fin 6) : ‖normal_coeffs q u b p i k‖ ≤ 1 := by
  simp [normal_coeffs, ProjectedGram.centerWeights, SideGram.cis,
    Complex.norm_exp, Complex.mul_re]

/-- Along the actual normal segment, the weighted third derivative has the
certified bound with the original frozen normal frame and target projection. -/
theorem third_bound (q : Phase) (u : Directions4) (b : Hessian4)
    (p : Parameters) (z : Normal) (t τ : ℝ) (in_ball : ‖z‖ ≤ τ) :
    ‖normal_jet (action normal_output) leftProjection q u b p z 3 t‖ ≤ 3386 * τ^3 := by
  let v := normal_coeffs q u b p
  let a := normalLift normalColumn z
  let C : Coefficients := fun i k => -rotate (stepWeights v a 0 t) i k
  have unit (i k) : ‖C i k‖ ≤ 1 := by
    simpa [C, rotate, norm_mul] using step_norm v (predictor_unit q u b p) a 0 t i k
  have raw :
      coordinate v (delta a) 0 3 t = pack (mixed C a a [a]) := by
    have eqn : coordinate v (delta a) 0 3 t =
        pack (fun i => PredictorJets.row (v i) (delta a i) (0 : Fin 6 → ℝ) 3 t) := rfl
    rw [eqn, third_row]
  rw [weighted_jet]
  change ‖action gram_output (WithLp.toLp 2 (coordinate v (delta a) 0 3 t))‖ ≤ _
  rw [raw]
  have cap0 : 0 ≤ (frameBound : ℝ) := by norm_num [frameBound]
  have tau0 := (norm_nonneg z).trans in_ball
  have anorm : ‖flatten a‖ ≤ (frameBound : ℝ) * τ :=
    (MatchedPhaseError.normal_bound z).trans (mul_le_mul_of_nonneg_left in_ball cap0)
  have bound := (Cap2346GramFactor.norm_le _).trans
    (mul_le_mul_of_nonneg_left (cubic_pack C unit a) (by norm_num : (0 : ℝ) ≤ 677))
  refine bound.trans ?_
  calc
    _ ≤ 677 * (5 * ((frameBound : ℝ) * τ)^3) := by gcongr
    _ = (677 * 5 * (frameBound : ℝ)^3) * τ^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [frameBound]) (pow_nonneg tau0 _)

/-- The posterior radius and certified weighted jets fit the published Cap001
normal-correction allowance on the true Gram solution. -/
theorem correction_bound (q : Phase) (u : Directions4) (b : Hessian4)
    (p : Parameters) (z : Normal) (small : ‖z‖ ≤ (59/50000 : ℝ))
    (gram_eq : gram (chart q u b p z) = (6 : ℂ) • (1 : CM))
    (h0 : ‖normal_jet (action normal_output) leftProjection q u b p z 0 0‖ ≤ (197/10000 : ℝ))
    (h1 : ‖action normal_output z -
      normal_jet (action normal_output) leftProjection q u b p z 1 0‖ ≤
      (156/5 : ℝ) * (59/50000))
    (h2 : ‖normal_jet (action normal_output) leftProjection q u b p z 2 0‖ ≤
      (984 : ℝ) * (59/50000)^2) :
    ‖action normal_output z‖ ≤ (21450745506647/375000000000000 : ℝ) := by
  have weighted := WeightedNormal.from_normal_jets (action normal_output) leftProjection q u b p z
    gram_eq (59/50000) (197/10000) (156/5) 984 3386 h0 h1 h2
    (fun t _ => third_bound q u b p z t (59/50000) small)
  exact weighted.trans_eq (by norm_num)

#print axioms correction_bound
#print axioms weighted_jet
#print axioms third_bound
run_cmd do
  for decl in #[``weighted_jet, ``third_bound, ``correction_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346WeightedJets
