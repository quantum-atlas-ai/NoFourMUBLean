import MUB6Joint.PilotBox.CenterJets2346
import MUB6Joint.PilotBox.SecondBinding2346
import MUB6Joint.PilotBox.CubicBinding2346
import MUB6Joint.PilotBox.QuarticBinding2346
import MUB6Joint.PilotBox.MixedBinding2346
import MUB6Joint.PilotBox.RayCoefficients
import MUB6Joint.PilotBox.JacobianBinding2346
import MUB6Joint.PilotBox.PhysicalBall2346

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.CertifiedBallJets2346
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open MatchedPhaseError (tangent quadratic)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal)
open DirectDifference (normalLift centerProducts)
open NormalBasis (normalColumn expanded xscale)
open TangentArithmetic
open FirstOrderGram (horizontalDirection phaseColumns)
open PhysicalBall2346 (CenterJets normalJet residualJet w u h)

private abbrev src := MUB6Joint.PilotBox.Seed2346.tables
private abbrev found := Group00.seed2346.frame
private abbrev m := Group00FrameData.frame2346
private abbrev uGrid := TangentArithmetic.corrected found m
private abbrev du := correctedScale found
private abbrev qGrid := QuadraticPhysical2346.grid
private abbrev dq := QuadraticPhysical2346.den

private theorem tangent_eq (d : Parameters) : tangent u d = horizontalDirection uGrid du d := rfl

private theorem quadratic_eq (d : Parameters) : quadratic h d =
    horizontalDirection qGrid dq (MixedTensor.dyad d d) := (QuadraticPhysical2346.along d).symm

private theorem tangent_columns (d : Parameters) :
    tangent u d = MixedTensor.along (MixedCoefficient.frame uGrid du) d := rfl

private theorem normal_columns (v : Normal) :
    normalLift normalColumn v = MixedTensor.along (MixedCoefficient.frame expanded xscale) v :=
  (QuadraticJacobian.normal_columns v).symm

private theorem power_le_one (d : Parameters) (hd : ‖d‖ ≤ 1) (k : ℕ) : ‖d‖^k ≤ 1 := by
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hd k

/-- All seven physical center estimates needed on the original seed 2346 follow from its
checked center, predictor and normal interval matrices. -/
theorem checked (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) : CenterJets H := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro d hd
    unfold residualJet
    rw [tangent_eq]
    exact (CenterJets2346.residual_origin H inside d _).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 1/65536))
  · intro d hd
    exact (SecondBinding2346.bound H inside d).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (power_le_one d hd 2) (by norm_num : (0:ℝ) ≤ 3/65536))
  · intro d hd
    unfold residualJet
    rw [tangent_eq,quadratic_eq]
    refine (CubicBinding2346.jet_bound H inside d).trans ?_
    convert mul_le_mul_of_nonneg_left (power_le_one d hd 3)
      (by norm_num : (0:ℝ) ≤ 12968427/32768 + 1/16384) using 1 <;> norm_num
  · intro d hd
    unfold residualJet
    rw [tangent_eq,quadratic_eq]
    exact (QuarticBinding2346.jet_bound H inside d).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (power_le_one d hd 4) (by norm_num : (0:ℝ) ≤ 9993991/32768))
  · intro d v _
    simpa only [normalJet,div_eq_mul_inv,mul_comm] using
      CenterJets2346.jac_origin H inside (tangent u d) (quadratic h d) v
  · intro d v hd
    unfold normalJet
    rw [RayCoefficients.first_at_zero,tangent_columns,normal_columns]
    exact (MixedBinding2346.projected_second H inside d v).trans
      (mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 1378961/65536))
        (norm_nonneg _))
  · intro d v hd
    unfold normalJet
    rw [tangent_eq,quadratic_eq]
    exact (JacobianBinding2346.jet_bound H inside d v).trans
      (mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (power_le_one d hd 2) (by norm_num : (0:ℝ) ≤ 3352213/16384))
        (norm_nonneg _))

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CertifiedBallJets2346
