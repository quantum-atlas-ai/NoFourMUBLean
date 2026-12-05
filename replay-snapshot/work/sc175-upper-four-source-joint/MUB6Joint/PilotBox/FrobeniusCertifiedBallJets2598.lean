import MUB6Joint.PilotBox.CenterJets2598
import MUB6Joint.PilotBox.SecondBinding2598
import MUB6Joint.PilotBox.FrobeniusCubicBinding2598
import MUB6Joint.PilotBox.FrobeniusQuarticBinding2598
import MUB6Joint.PilotBox.FrobeniusMixedBinding2598
import MUB6Joint.PilotBox.RayCoefficients
import MUB6Joint.PilotBox.FrobeniusJacobianBinding2598
import MUB6Joint.PilotBox.FrobeniusPhysicalBall2598

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.FrobeniusCertifiedBallJets2598
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open MatchedPhaseError (tangent quadratic)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal)
open DirectDifference (normalLift centerProducts)
open NormalBasis (normalColumn expanded xscale)
open TangentArithmetic
open FirstOrderGram (horizontalDirection phaseColumns)
open FrobeniusPhysicalBall2598 (CenterJets normalJet residualJet w u h)

private abbrev src := MUB6Joint.PilotBox.Seed2598.tables
private abbrev found := Group00.seed2598.frame
private abbrev m := Group00FrameData.frame2598
private abbrev uGrid := TangentArithmetic.corrected found m
private abbrev du := correctedScale found
private abbrev qGrid := QuadraticPhysical2598.grid
private abbrev dq := QuadraticPhysical2598.den

private theorem tangent_eq (d : Parameters) : tangent u d = horizontalDirection uGrid du d := rfl

private theorem quadratic_eq (d : Parameters) : quadratic h d =
    horizontalDirection qGrid dq (MixedTensor.dyad d d) := (QuadraticPhysical2598.along d).symm

private theorem tangent_columns (d : Parameters) :
    tangent u d = MixedTensor.along (MixedCoefficient.frame uGrid du) d := rfl

private theorem normal_columns (v : Normal) :
    normalLift normalColumn v = MixedTensor.along (MixedCoefficient.frame expanded xscale) v :=
  (QuadraticJacobian.normal_columns v).symm

private theorem power_le_one (d : Parameters) (hd : ‖d‖ ≤ 1) (k : ℕ) : ‖d‖^k ≤ 1 := by
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hd k

/-- All seven physical center estimates needed on the original seed 2598 follow from its
checked center, predictor and normal interval matrices. -/
theorem checked (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) : CenterJets H := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro d hd
    unfold residualJet
    rw [tangent_eq]
    exact (CenterJets2598.residual_origin H inside d _).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 1/65536))
  · intro d hd
    exact (SecondBinding2598.bound H inside d).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (power_le_one d hd 2) (by norm_num : (0:ℝ) ≤ 1/32768))
  · intro d hd
    unfold residualJet
    rw [tangent_eq,quadratic_eq]
    refine (FrobeniusCubicBinding2598.jet_bound H inside d).trans ?_
    exact mul_le_mul_of_nonneg_left (power_le_one d hd 3) (by norm_num : (0:ℝ) ≤ 16195375/65536)
  · intro d hd
    unfold residualJet
    rw [tangent_eq,quadratic_eq]
    exact (FrobeniusQuarticBinding2598.jet_bound H inside d).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (power_le_one d hd 4) (by norm_num : (0:ℝ) ≤ 196793/1024))
  · intro d v _
    simpa only [normalJet,div_eq_mul_inv,mul_comm] using
      CenterJets2598.jac_origin H inside (tangent u d) (quadratic h d) v
  · intro d v hd
    unfold normalJet
    rw [RayCoefficients.first_at_zero,tangent_columns,normal_columns]
    exact (FrobeniusMixedBinding2598.projected_second H inside d v).trans
      (mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 1098777/65536))
        (norm_nonneg _))
  · intro d v hd
    unfold normalJet
    rw [tangent_eq,quadratic_eq]
    exact (FrobeniusJacobianBinding2598.jet_bound H inside d v).trans
      (mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (power_le_one d hd 2) (by norm_num : (0:ℝ) ≤ 8427647/65536))
        (norm_nonneg _))

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusCertifiedBallJets2598
