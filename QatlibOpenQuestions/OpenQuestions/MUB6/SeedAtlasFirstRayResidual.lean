module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicPhysical
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectTubeBudget
import Mathlib.Tactic.NormNum

/-!
# Uniform projected Taylor residual along first-seed rays
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
open Matrix Metric StoredJacobian
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0
open PhysicalNormalMap (Parameters)
open WholeBall.Seed0 (calibrated)
open FirstPredictorOrigin (lineJet gramWeights)
open ForcedCompletion.Seed0 (actualH)

/-- At a Hadamard center the projected phasor curve has no constant term,
because all fifteen pairs of different rows are orthogonal. -/
theorem value_zero (h v : Space) (p : Parameters)
    (gram : actualH h v * (actualH h v)ᴴ = (6 : ℂ) • 1) :
    lineJet h v p 0 0 = 0 := by
  have weighted (i : P) : ∑ k, gramWeights (actualH h v) i k = 0 := by
    have g := congrFun (congrFun gram (rows i).1) (rows i).2
    simpa [gramWeights, Matrix.mul_apply, Matrix.smul_apply, different_rows] using g
  have zeroRow (a b : ProjectedPredictor.Directions) (i : Fin 30) :
      ProjectedPredictor.coordinate (gramWeights (actualH h v)) a b 0 0 i = 0 := by
    simp [ProjectedPredictor.coordinate, PredictorJets.row, PredictorJets.term,
      PredictorJets.coeff, weighted]
  simp only [lineJet, ProjectedPredictor.projected, funext (zeroRow _ _),
    Pi.zero_def.symm, Matrix.mulVec_zero, map_zero]

/-- The entire interval along any unit direction satisfies the third-, fourth-
and fifth-order residual budget with the same physical center and inverse. -/
theorem ray_residual (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε)
    (flat : ∀ i k, ‖actualH h v i k‖ = 1)
    (gram : actualH h v * (actualH h v)ᴴ = (6 : ℂ) • 1)
    (p : Parameters) (unit : ‖p‖ = 1)
    (t : ℝ) (ht : t ∈ Set.Icc 0 (calibrated.r : ℝ)) :
    ‖lineJet h v p 0 t‖ ≤ (16/5 : ℝ)*t^3/6 +
      (calibrated.t4 : ℝ)*t^4/24 + (calibrated.l5 : ℝ)*t^5/120 := by
  obtain ⟨fourth, fifth⟩ := HigherJets.true_higher_predictor_jets h v hh hv flat p unit
  have four : ‖lineJet h v p 4 0‖ ≤ (calibrated.t4 : ℝ) := by
    rw [lineJet_physical]
    exact fourth
  have five (s : ℝ) (hs : s ∈ Set.Icc 0 (calibrated.r : ℝ)) :
      ‖lineJet h v p 5 s‖ ≤ (calibrated.l5 : ℝ) := by
    rw [lineJet_physical]
    exact fifth s hs
  exact ProjectedPredictor.true_predictor_remainder _ _ _ _ _ _ _ _
    (value_zero h v p gram) (FirstPredictorOrigin.first_jet_zero h v hh hv p)
    (FirstPredictorOrigin.second_jet_zero h v hh hv p)
    ((physical_third_bound h v hh hv flat p unit).trans (by norm_num)) four five t ht

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
