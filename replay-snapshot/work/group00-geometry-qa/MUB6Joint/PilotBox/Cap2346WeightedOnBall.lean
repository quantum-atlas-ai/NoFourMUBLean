import MUB6Joint.PilotBox.Cap2346CenterWeightedTensors
import MUB6Joint.PilotBox.Cap2346WeightedTaylor
import MUB6Joint.PilotBox.Cap2346ActualHessian
import MUB6Joint.PilotBox.Cap2346JetBudget
import MUB6Joint.PilotBox.PhysicalTaylorOrigin

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace MUB6Joint.PilotBox.Cap2346WeightedOnBall
open Matrix Set
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open Cap2346AffineResidual (sourceRadius tangentFrame phaseHessian)
open Cap2346Output (normal_output)
open Cap2346WeightedJets (leftProjection)
open CornerOutputMatrix (action)
open DirectDifference (normalLift centerProducts)
open GramContinuation (Phase CM gram phaseMatrix6)
open GramVariation (delta)
open MatchedChart (chart)
open MatchedPhaseError (flatten tangent quadratic)
open NormalBasis (horizontal normalColumn frameBound)
open PhysicalNormalMap (Parameters)
open ProjectedGram (centerWeights)
open ProjectedPredictor (Normal)
open QuadraticRayJacobian (normalWeight)
open WeightedNormal (normal_jet)

private abbrev src := MUB6Joint.PilotBox.Seed2346.tables
private noncomputable def speed0 : ℝ := 1 + 1/10^8
private noncomputable def bend : ℝ := (frameBound : ℝ) * (990943/65536)
private noncomputable def speed : ℝ := speed0 + sourceRadius*bend
private noncomputable def fifth : ℝ := 677*(70*speed^3*bend+10*speed^5+75*bend^2*speed)
private noncomputable def third : ℝ := 677*(frameBound : ℝ)*(7*speed^3+15*speed*bend)

private theorem exact_radius : sourceRadius = (5764607523034235 : ℝ)/288230376151711744 := by
  exact_mod_cast (show Group00.seed2346.radius = 5764607523034235/288230376151711744 by decide +kernel)

private theorem slope (d : Parameters) (hd : ‖d‖ ≤ 1) : ‖flatten (tangent tangentFrame d)‖ ≤ speed0 := by
  have c0 : 0 ≤ speed0 := by norm_num [speed0]
  exact (TangentControl2346.phase_norm d).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd c0)

private theorem curvature (d : Parameters) (hd : ‖d‖ ≤ 1) : ‖flatten (quadratic phaseHessian d)‖ ≤ bend := by
  have h := QuadraticFrameNorm.phase_quad2346 d
  have step : ‖d‖^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hd 2
  have c0 : 0 ≤ bend := by norm_num [bend,frameBound]
  exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left step c0)

private theorem position {k : ℕ} (p : Parameters) (hp : ‖p‖ ≤ 1) : ‖p‖^k ≤ 1 := by
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hp k

/-- The weighted residual is at most 3/125 throughout the original source parameter ball. -/
theorem residual (q : Phase) (H : Matrix (Fin 6) (Fin 6) ℂ)
    (base : H = phaseMatrix6 q) (first : ∀ i, H i 0 = 1) (phys : FourierPilot.Physical H)
    (inside : ∀ i j, (box src (1/2^26) i j).Mem (H i j))
    (p : Parameters) (hp : ‖p‖ ≤ sourceRadius) (z : Normal) :
    ‖normal_jet (action normal_output) leftProjection (horizontal q) tangentFrame phaseHessian p z 0 0‖ ≤
      (3/125 : ℝ) := by
  have zero := PhysicalTaylorOrigin.residual_zero H q base first phys.2.1
    leftProjection tangentFrame phaseHessian
  have weights := PhysicalTaylorOrigin.weights H q base first
  have unit := PhysicalTaylorOrigin.unit_le H q base first phys.1
  refine (Cap2346WeightedTaylor.residual (horizontal q) tangentFrame phaseHessian
    sourceRadius (1563/65536) (3*1563/65536) 17172 16434 fifth zero ?_ ?_ ?_ ?_ ?_ p hp z).trans ?_
  · intro d hd
    rw [weights]
    exact ((Cap2346CenterWeightedTensors.small_jets H inside d z).1).trans
      (by linarith only [hd])
  · intro d hd
    rw [weights]
    exact ((Cap2346CenterWeightedTensors.small_jets H inside d z).2.1).trans
      (by linarith only [position (k := 2) d hd])
  · intro d hd
    rw [weights]
    exact (Cap2346CenterWeightedTensors.residual_three H inside d).trans
      (by linarith only [position (k := 3) d hd])
  · intro d hd
    rw [weights]
    exact (Cap2346CenterWeightedTensors.residual_four H inside d).trans
      (by linarith only [position (k := 4) d hd])
  · intro d hd t ht
    exact Cap2346WeightedRays.fifth (centerWeights (horizontal q)) unit _ _ speed0 bend sourceRadius
      (slope d hd) (curvature d hd) t ht
  · calc
      _ ≤ (1563/65536 : ℝ)*sourceRadius+(3*1563/65536)*sourceRadius^2/2+
          17172*sourceRadius^3/6+16434*sourceRadius^4/24+fifth*sourceRadius^5/120 := by
        have h5 : 0 ≤ fifth := by norm_num [fifth,speed,speed0,bend,exact_radius,frameBound]
        gcongr
      _ ≤ _ := by norm_num [fifth,speed,speed0,bend,exact_radius,frameBound]

/-- The weighted normal differential defect is bounded on every original source parameter. -/
theorem normal_defect (q : Phase) (H : Matrix (Fin 6) (Fin 6) ℂ)
    (base : H = phaseMatrix6 q) (first : ∀ i, H i 0 = 1) (phys : FourierPilot.Physical H)
    (inside : ∀ i j, (box src (1/2^26) i j).Mem (H i j))
    (p : Parameters) (hp : ‖p‖ ≤ sourceRadius) (z : Normal) :
    ‖action normal_output z - normal_jet (action normal_output) leftProjection
      (horizontal q) tangentFrame phaseHessian p z 1 0‖ ≤ (533/20 : ℝ)*‖z‖ := by
  have rpos : 0 < sourceRadius := by norm_num [exact_radius]
  let d := sourceRadius⁻¹ • p
  have hd : ‖d‖ ≤ 1 := by
    change ‖sourceRadius⁻¹ • p‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr rpos.le)]
    exact (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr rpos.le)).trans_eq (inv_mul_cancel₀ rpos.ne')
  have dir : sourceRadius • d = p := by
    rw [show d = sourceRadius⁻¹ • p from rfl, smul_smul, mul_inv_cancel₀ rpos.ne', one_smul]
  have weights := PhysicalTaylorOrigin.weights H q base first
  have unit := PhysicalTaylorOrigin.unit_le H q base first phys.1
  rw [← dir]
  refine (Cap2346WeightedTaylor.normal_defect (horizontal q) tangentFrame phaseHessian d z sourceRadius
    ((1563/2048)*‖z‖) (1180*‖z‖) (9890*‖z‖) (third*‖z‖)
    ?_ ?_ ?_ ?_ sourceRadius ⟨rpos.le, le_rfl⟩).trans ?_
  · rw [weights]
    exact (Cap2346CenterWeightedTensors.small_jets H inside d z).2.2
  · rw [weights]
    exact (Cap2346CenterWeightedTensors.normal_one H inside d z).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hd]) (norm_nonneg _))
  · rw [weights]
    exact (Cap2346CenterWeightedTensors.normal_two H inside d z).trans
      (mul_le_mul_of_nonneg_right (by linarith only [position (k := 2) d hd]) (norm_nonneg _))
  · intro t ht
    refine (Cap2346WeightedRays.normal_third (centerWeights (horizontal q)) unit
      _ _ (normalLift normalColumn z) speed0 bend ((frameBound : ℝ)*‖z‖) sourceRadius
      (slope d hd) (curvature d hd) (MatchedPhaseError.normal_bound z) t ht).trans_eq ?_
    unfold third speed
    ring
  · calc
      _ = ((1563/2048 : ℝ)+1180*sourceRadius+9890*sourceRadius^2/2+third*sourceRadius^3/6)*‖z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by norm_num [third,speed,speed0,bend,exact_radius,frameBound]) (norm_nonneg _)

/-- The normal displacement of the actual continuation fits the target correction budget. -/
theorem correction (q : Phase) (H : Matrix (Fin 6) (Fin 6) ℂ)
    (base : H = phaseMatrix6 q) (first : ∀ i, H i 0 = 1) (phys : FourierPilot.Physical H)
    (inside : ∀ i j, (box src (1/2^26) i j).Mem (H i j))
    (p : Parameters) (hp : ‖p‖ ≤ sourceRadius) (z : Normal) (hz : ‖z‖ ≤ (59/50000 : ℝ))
    (actual : gram (chart (horizontal q) tangentFrame phaseHessian p z) = (6:ℂ) • (1:CM)) :
    ‖action normal_output z‖ ≤ (21387701556647/375000000000000 : ℝ) := by
  apply Cap2346JetBudget.correction_bound (horizontal q) tangentFrame phaseHessian p z hz actual
  · exact residual q H base first phys inside p hp z
  · exact (normal_defect q H base first phys inside p hp z).trans
      (mul_le_mul_of_nonneg_left hz (by norm_num))
  · exact Cap2346ActualHessian.second_on_ball (horizontal q) H p z inside
      (by intro i k; exact congrFun (congrFun (PhysicalTaylorOrigin.weights H q base first) i) k) hp hz

#print axioms correction
run_cmd do
  for decl in #[``residual, ``normal_defect, ``correction] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346WeightedOnBall
