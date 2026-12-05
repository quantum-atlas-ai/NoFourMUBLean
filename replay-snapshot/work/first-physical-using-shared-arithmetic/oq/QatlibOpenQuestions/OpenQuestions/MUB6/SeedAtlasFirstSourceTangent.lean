module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrueTangentSize
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedPhaseError
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceChartCoordinates
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# The first actual tangent and the stored 36-by-4 frame in the published phase coordinates
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 Neighborhood.Seed0
open NormalBasis (Cell frame normalColumn normalCombination coordinate seedCell)
open NormalGram (lift)
open NormalGram.Seed0 (length canonicalLeft)
open ForcedCompletion.Seed0 (actualH)
open ExactCenterGram (normalJac)
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (TangentNormal tangentColumn)
open MatchedPhaseError (flatten)

noncomputable def normalCoefficients (h v : Space) : TangentNormal :=
  -((canonicalLeft (normalJac (actualH h v))*(jac (actualH h v)*seedFrame))*lift originalFrame)

noncomputable def phaseColumn (A : Matrix Cell Param ℝ) (j : Param) : GramContinuation.Phase :=
  fun i k => A (i,k) j

/-- The published predictor has columns V Mθ + X Z₁, where Z₁ uses the actual center. -/
theorem source_columns (h v : Space) :
    tangentColumn (lift originalFrame) (normalCoefficients h v) = phaseColumn (tangent (actualH h v)) := by
  let H := actualH h v
  let M := lift originalFrame
  let U := canonicalLeft (normalJac H)*(jac H*seedFrame)
  have e : tangent H = seedFrame*M + frame*(normalCoefficients h v) := by
    change (seedFrame-frame*U)*M = seedFrame*M + frame*(-(U*M))
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_neg,sub_eq_add_neg]
  ext j i k
  rw [show actualH h v = H from rfl,e]
  simp only [tangentColumn,phaseColumn,normalCombination,Matrix.add_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,seedFrame,frame]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun n _ => mul_comm _ _))
    (Finset.sum_congr rfl (fun n _ => mul_comm _ _))

private theorem phase_column_action (A : Matrix Cell Param ℝ) (p : Parameters) (i : Cell) :
    flatten (MatchedPhaseError.tangent (phaseColumn A) p) i = (A *ᵥ (fun j => p j)) i := by
  change (∑ j, p j • phaseColumn A j) i.1 i.2 = _
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,phaseColumn,mulVec,dotProduct]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- For every real parameter in the original closed ball, the source-stored linear predictor
is within the calibrated first-order allowance at both true side roots. -/
theorem source_tangent_on_ball (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (p : Parameters)
    (hp : p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ)) :
    ‖flatten (MatchedPhaseError.tangent (tangentColumn (lift originalFrame) (normalCoefficients h v)) p) -
      flatten (MatchedPhaseError.tangent (phaseColumn sourceFrame) p)‖ ≤
      (WholeBall.Seed0.calibrated.r:ℝ)*(WholeBall.Seed0.calibrated.gapU:ℝ) := by
  let u := tangent (actualH h v)
  let x : Param → ℝ := fun j => p j
  have n : length x = ‖p‖ := by
    change Real.sqrt (∑ j,(p j)^2) = ‖p‖
    rw [← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]
  have b := (frame_directions (u-sourceFrame) x).trans
    (mul_le_mul_of_nonneg_right (true_tangent_error h v hh hv) (NormalGram.Seed0.length_nonneg x))
  rw [n] at b
  rw [source_columns]
  let y := flatten (MatchedPhaseError.tangent (phaseColumn u) p) -
    flatten (MatchedPhaseError.tangent (phaseColumn sourceFrame) p)
  have ey (i : Cell) : y i = ((u-sourceFrame)*ᵥx) i := by
    change flatten (MatchedPhaseError.tangent (phaseColumn u) p) i -
      flatten (MatchedPhaseError.tangent (phaseColumn sourceFrame) p) i = _
    rw [phase_column_action,phase_column_action,Matrix.sub_mulVec]
    rfl
  have en : ‖y‖ = length ((u-sourceFrame)*ᵥx) := by
    change ‖y‖ = Real.sqrt (∑ i, ( ((u-sourceFrame)*ᵥx) i)^2)
    simp only [← ey, ← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]
  change ‖y‖ ≤ _
  rw [en]
  have pr : ‖p‖ ≤ (WholeBall.Seed0.calibrated.r:ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hp
  have g : (WholeBall.Seed0.calibrated.gapU:ℝ) = 1/4000 := by norm_num [WholeBall.Seed0.calibrated]
  rw [g]
  exact b.trans (by rw [mul_comm (1/4000:ℝ)]; exact mul_le_mul_of_nonneg_right pr (by norm_num))

#print axioms source_tangent_on_ball
run_cmd do
  for n in [``source_columns,``source_tangent_on_ball] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent
