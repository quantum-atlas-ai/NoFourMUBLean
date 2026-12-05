module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTangentFormula
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalNormalMap

/-!
# The source seed's actual first and second normal corrections cancel their projected residuals
oq_supports: mub6
-/

@[expose] public section

open Matrix Metric
open scoped ContDiff
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SeedZeroPredictor

open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 NormalGram NormalBasis StoredJacobian ExactCenterGram FirstTangent
open ProjectedPredictor PhysicalNormalMap ForcedCompletion.Seed0 (actualH)

abbrev PairParam := Fin 4 × Fin 4

noncomputable def weights (h : H6) : Coefficients := fun p k =>
  h (rows p).1 k*star (h (rows p).2 k)

def difference {n : Type*} (a : Matrix Cell n ℝ) (p : P) (k : Fin 6) (j : n) : ℝ :=
  a ((rows p).1,k) j - a ((rows p).2,k) j

noncomputable def inverse (h : H6) : Matrix N K ℝ := NormalGram.Seed0.canonicalLeft (normalJac h)

noncomputable def secondTensor (h : H6) : Matrix K PairParam ℝ := Matrix.of fun i j =>
  let p := rowIndex i
  let out := ∑ k, -(weights h p k)*((difference (tangent h) p k j.1*difference (tangent h) p k j.2:ℝ):ℂ)
  if isImag i then out.im else out.re

noncomputable def secondFrame (h : H6) : Matrix Cell PairParam ℝ :=
  -(frame*(inverse h*secondTensor h))

theorem cancels_first (h : H6) (left : inverse h*normalJac h=1) :
    inverse h*(jac h*tangent h)=0 := by
  have wx : inverse h*(jac h*frame)=1 := by rw [jac_frame]; exact left
  calc
    _ = (inverse h*(jac h*seedFrame)-
      (inverse h*(jac h*frame))*(inverse h*(jac h*seedFrame)))*lift Neighborhood.Seed0.originalFrame := by
      simp only [tangent,inverse,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    _ = _ := by rw [wx,Matrix.one_mul,sub_self,Matrix.zero_mul]

theorem cancels_second (h : H6) (left : inverse h*normalJac h=1) :
    inverse h*(secondTensor h+jac h*secondFrame h)=0 := by
  have wx : inverse h*(jac h*frame)=1 := by rw [jac_frame]; exact left
  calc
    _ = inverse h*secondTensor h-(inverse h*(jac h*frame))*(inverse h*secondTensor h) := by
      simp only [secondFrame,Matrix.mul_add,Matrix.mul_neg,Matrix.mul_assoc,sub_eq_add_neg]
    _ = _ := by rw [wx,Matrix.one_mul,sub_self]

theorem first_seed_corrections (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    let H := actualH h v
    inverse H*(jac H*tangent H)=0 ∧ inverse H*(secondTensor H+jac H*secondFrame H)=0 := by
  have left : inverse (actualH h v)*normalJac (actualH h v)=1 := (exact_center_gram h v hh hv).2.2
  exact ⟨cancels_first _ left,cancels_second _ left⟩

/-- Every coefficient is prescribed by the source first-center matrix and its published normal and seed frames. -/
noncomputable def sourceMap (h v : Space) : Parameters × Normal → Normal :=
  let H := actualH h v
  equation (inverse H) (weights H) (difference (tangent H))
    (fun p k j l => difference (secondFrame H) p k (j,l)) (difference frame)

theorem sourceMap_smooth (h v : Space) : ContDiff ℝ ω (sourceMap h v) :=
  joint_smooth _ _ _ _ _

theorem first_source_graph (h v : Space)
    (jac : ∀ p∈closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ∀ y∈closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal-fderiv ℝ (sourceMap h v) (p,y) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖≤(WholeBall.Seed0.calibrated.rate:ℝ))
    (res : ∀ p∈closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ‖sourceMap h v (p,0)‖≤(WholeBall.Seed0.calibrated.residual:ℝ)) :
    ∃ f : Parameters→Normal, (∀p∈closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
        f p∈ball 0 (WholeBall.Seed0.calibrated.tau:ℝ) ∧ sourceMap h v (p,f p)=0) ∧
      ContinuousOn f (closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (WholeBall.Seed0.calibrated.r:ℝ)) :=
  WholeBall.Seed0.calibrated.analytic_graph WholeBall.Seed0.calibrated_passes _
    (fun _ _ _ _ => (sourceMap_smooth h v).contDiffAt) jac res

end QatlibOpenQuestions.MUB6.SeedAtlas.SeedZeroPredictor
