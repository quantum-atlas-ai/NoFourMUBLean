import MUB6Joint.PilotBox.Cap2346WeightedJets
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectPhaseVariation
import Mathlib.Tactic.GCongr

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace MUB6Joint.PilotBox.Cap2346HessianShift
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open Cap2346Output (normal_output gram_output)
open Cap2346WeightedJets (leftProjection)
open CornerOutputMatrix (action)
open DirectDifference (differenceWeight dividedPhase divided_factor norm_dividedPhase)
open ExactCenterGram (pack pack_length)
open GramVariation (Phase delta bilinear mixed mixed_bound factors)
open HessianWeights (flat_energy)
open HigherJets (project)
open MatchedPhaseError (flatten)
open ProjectedPredictor (Coefficients)

/-- The normalized target readout of the projected complex Gram row vector. -/
noncomputable def target (g : StoredJacobian.P → ℂ) :=
  action normal_output (project leftProjection g)

private theorem target_as_gram (g : StoredJacobian.P → ℂ) :
    target g = action gram_output (WithLp.toLp 2 (pack g)) := by
  have packing : project leftProjection g = action leftProjection (WithLp.toLp 2 (pack g)) := by
    apply PiLp.ext
    intro i
    rfl
  unfold target
  rw [packing]
  exact Cap2346Output.projected_action _

private theorem perturbation (c : Coefficients) (a z : Phase) :
    bilinear (fun i k => -(c i k * Complex.exp (Complex.I * (delta a i k : ℂ)))) z z -
      bilinear (fun i k => -c i k) z z =
        mixed (fun i k => Complex.I * differenceWeight c a i k) z z [a] := by
  funext i
  simp only [Pi.sub_apply, bilinear, mixed, factors,
    mul_one, ← Finset.sum_sub_distrib, Complex.ofReal_mul, differenceWeight]
  refine Finset.sum_congr rfl fun k _ => ?_
  have factor := divided_factor (c i k) (delta a i k)
  have step := congrArg (fun b : ℂ => Complex.I * b) factor
  have scalar : -(c i k * Complex.exp (Complex.I * (delta a i k : ℂ))) - -(c i k) =
      Complex.I * (-c i k * dividedPhase (delta a i k)) * (delta a i k : ℂ) := by
    calc
      _ = Complex.I * (Complex.I * c i k * (Complex.exp (Complex.I * (delta a i k : ℂ)) - 1)) := by
        have sq : Complex.I * (Complex.I * c i k * (Complex.exp (Complex.I * (delta a i k : ℂ)) - 1)) =
            Complex.I^2 * c i k * (Complex.exp (Complex.I * (delta a i k : ℂ)) - 1) := by ring
        rw [sq, Complex.I_sq]
        ring
      _ = _ := step.trans (by ring)
  rw [← sub_mul, scalar]

private theorem mixed_gram (c : Coefficients) (a z : Phase) (unit : ∀ i k, ‖c i k‖ ≤ 1) :
    ‖WithLp.toLp 2 (pack (mixed c z z [a]))‖ ≤ 5 * ‖flatten a‖ * ‖flatten z‖^2 := by
  let g := mixed c z z [a]
  have norm_eq : ‖WithLp.toLp 2 (pack g)‖ = Real.sqrt (∑ i, ‖g i‖^2) := by
    rw [← pack_length]
    change ‖WithLp.toLp 2 (pack g)‖ = Real.sqrt (∑ i, (WithLp.toLp 2 (pack g) i)^2)
    rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_eq]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have raw := mixed_bound c 1 zero_le_one unit z z [a]
  simp only [one_pow, mul_one, GramVariation.tailEnergy, List.length_cons, List.length_nil,
    zero_add, pow_one, ← flat_energy] at raw
  have square : (5 * ‖flatten a‖ * ‖flatten z‖^2)^2 =
      (25 : ℝ) * ‖flatten z‖^2 * ‖flatten z‖^2 * ‖flatten a‖^2 := by ring
  rw [square]
  exact raw.trans (by gcongr; norm_num)

/-- The actual target readout of the normal Hessian moves by at most 3385 times
    the phase displacement and the squared norm of the ambient normal direction. -/
theorem variation (c : Coefficients) (a z : Phase) (unit : ∀ i k, ‖c i k‖ ≤ 1) :
    ‖target (bilinear (fun i k => -(c i k * Complex.exp (Complex.I * (delta a i k : ℂ)))) z z -
      bilinear (fun i k => -c i k) z z)‖ ≤ 3385 * ‖flatten a‖ * ‖flatten z‖^2 := by
  rw [perturbation, target_as_gram]
  have unit' (i : StoredJacobian.P) (k : Fin 6) : ‖Complex.I * differenceWeight c a i k‖ ≤ 1 := by
    simp only [norm_mul, Complex.norm_I, one_mul, differenceWeight, norm_neg]
    calc
      _ ≤ 1 * ‖dividedPhase (delta a i k)‖ := mul_le_mul_of_nonneg_right (unit i k) (norm_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using norm_dividedPhase (delta a i k)
  apply (Cap2346GramFactor.norm_le _).trans
  exact (mul_le_mul_of_nonneg_left (mixed_gram _ a z unit') (by norm_num : (0 : ℝ) ≤ 677)).trans_eq
    (by ring)

#print axioms variation
run_cmd do
  for ax in ← Lean.collectAxioms ``variation do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346HessianShift
