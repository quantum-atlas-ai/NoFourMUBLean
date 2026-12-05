module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasHigherJetBounds
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrueSourceQuadratic
import Lean.Util.CollectAxioms

/-!
# The true first seed's fourth and fifth predictor jets for every unit parameter direction
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 StoredJacobian GramVariation ProjectedPredictor
open ForcedCompletion.Seed0 (actualH)
open NormalGram.Seed0 (length canonicalLeft)
open ExactCenterGram (normalJac)
open MatchedPhaseError (flatten quadratic)
open PhysicalNormalMap (Parameters)
open FirstHessian (along trueNormalTensor)

noncomputable def weightAt (h v : Space) : Coefficients := fun i k =>
  actualH h v (rows i).1 k * star (actualH h v (rows i).2 k)

noncomputable def directionAt (h v : Space) (p : Parameters) : Phase :=
  along (FirstTangent.tangent (actualH h v)) p

noncomputable def curvatureAt (h v : Space) (p : Parameters) : Phase :=
  quadratic (SourceChartCoordinates.quadraticColumn (HessianTensorTransport.coefficients (trueNormalTensor h v))) p

theorem true_higher_predictor_jets (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε)
    (physical : ∀ i k, ‖actualH h v i k‖=1) (p : Parameters) (unit : ‖p‖=1) :
    let W := canonicalLeft (normalJac (actualH h v))
    let Z := weightAt h v
    let a := delta (directionAt h v p)
    let b := delta (curvatureAt h v p)
    ‖projected W Z a b 4 0‖ ≤ (WholeBall.Seed0.calibrated.t4:ℝ) ∧
      ∀ t ∈ Set.Icc 0 (WholeBall.Seed0.calibrated.r:ℝ),
        ‖projected W Z a b 5 t‖ ≤ (WholeBall.Seed0.calibrated.l5:ℝ) := by
  dsimp only
  have hz (i : P) (k : Fin 6) : ‖weightAt h v i k‖ ≤ 1 := by simp [weightAt,physical]
  have L : length (fun j => p j) = 1 := by
    change Real.sqrt (∑ j,(p j)^2) = 1
    rw [← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _),unit]
  have A : ‖flatten (directionAt h v p)‖ ≤ 1000251/1000000 := by
    rw [directionAt,along,FirstHessian.phaseOf_length]
    have g := FirstTangent.actual_tangent_operator h v hh hv (fun j => p j)
    rw [L,mul_one] at g
    exact g.trans (by norm_num)
  have B : ‖flatten (curvatureAt h v p)‖ ≤ 1319/1000 := by
    have b := FirstHessian.true_source_quadratic_direction h v hh hv p
    simpa only [unit,one_pow,mul_one,curvatureAt] using b
  constructor
  · apply (fourth_at_center h v hh hv _ hz _ _ (A.trans (by norm_num)) B).trans
    norm_num [WholeBall.Seed0.calibrated]
  · intro t ht
    apply (fifth_on_interval h v hh hv _ hz _ _ A B t ht).trans
    norm_num [WholeBall.Seed0.calibrated]

#print axioms true_higher_predictor_jets
run_cmd do
  for ax in ← Lean.collectAxioms ``true_higher_predictor_jets do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets
