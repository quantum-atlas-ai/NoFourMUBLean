module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorCoordinates
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstPredictorScalars
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasAnalyticGraph
import Mathlib.Tactic.FunProp

/-!
# Joint analyticity of the source normal equation on its four parameters and 21 unknowns
oq_supports: mub6
-/

@[expose] public section

open Matrix Metric
open scoped ContDiff
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PhysicalNormalMap

open StoredJacobian ProjectedPredictor
abbrev Parameters := EuclideanSpace ℝ (Fin 4)
abbrev Slope := P→Fin 6→Fin 4→ℝ
abbrev Curvature := P→Fin 6→Fin 4→Fin 4→ℝ
abbrev Normals := P→Fin 6→Fin 21→ℝ
abbrev Coordinates := (Fin 4→ℝ)×(Fin 21→ℝ)

def velocity (s : Slope) (p : Fin 4→ℝ) (i : P) (k : Fin 6) : ℝ := ∑ j, s i k j*p j

def acceleration (h : Curvature) (p : Fin 4→ℝ) (i : P) (k : Fin 6) : ℝ :=
  ∑ j, ∑ l, h i k j l*p j*p l

noncomputable def shift (s : Slope) (h : Curvature) (d : Normals) (x : Coordinates) (i : P) (k : Fin 6) : ℝ :=
  velocity s x.1 i k+acceleration h x.1 i k/2+∑ j, d i k j*x.2 j

noncomputable def gramRow (z : Coefficients) (s : Slope) (h : Curvature) (d : Normals)
    (x : Coordinates) (p : P) : ℂ :=
  ∑ k, z p k*Complex.exp (Complex.I*(shift s h d x p k:ℂ))

noncomputable def raw (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (s : Slope) (h : Curvature)
    (d : Normals) (x : Coordinates) (i : Fin 21) : ℝ :=
  ∑ j, w i j*(if isImag j then (gramRow z s h d x (rowIndex j)).im else (gramRow z s h d x (rowIndex j)).re)

noncomputable def coordinates (p : Parameters×Normal) : Coordinates :=
  ⟨PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ) p.1,
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ) p.2⟩

noncomputable def equation (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (s : Slope)
    (h : Curvature) (d : Normals) (x : Parameters×Normal) : Normal :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm (raw w z s h d (coordinates x))

theorem joint_smooth (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (s : Slope)
    (h : Curvature) (d : Normals) : ContDiff ℝ ω (equation w z s h d) := by
  have angle (i : P) (k : Fin 6) : ContDiff ℝ ω (fun x : Coordinates => shift s h d x i k) := by
    unfold shift velocity acceleration
    fun_prop
  have rows (p : P) : ContDiff ℝ ω (fun x : Coordinates => gramRow z s h d x p) := by
    unfold gramRow
    apply ContDiff.sum
    intro k _
    have lift : ContDiff ℝ ω (fun x : Coordinates => (shift s h d x p k:ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (angle p k)
    exact contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul lift))
  have allraw : ContDiff ℝ ω (raw w z s h d) := by
    apply contDiff_pi.mpr
    intro i
    unfold raw
    apply ContDiff.sum
    intro j _
    by_cases which : isImag j=true
    · simp only [which,ite_true]
      exact contDiff_const.mul (Complex.imCLM.contDiff.comp (rows _))
    · simp only [which]
      exact contDiff_const.mul (Complex.reCLM.contDiff.comp (rows _))
  have coord : ContDiff ℝ ω coordinates := by
    unfold coordinates
    fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm.contDiff.comp (allraw.comp coord)

/-- The parameter and normal balls use their Euclidean norms, matching the source's Frobenius estimates. -/
theorem calibrated_graph (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (s : Slope)
    (h : Curvature) (d : Normals)
    (jac : ∀ p∈closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ∀ y∈closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (equation w z s h d) (p,y) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (WholeBall.Seed0.calibrated.rate:ℝ))
    (res : ∀ p∈closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ‖equation w z s h d (p,0)‖≤(WholeBall.Seed0.calibrated.residual:ℝ)) :
    ∃ f : Parameters→Normal,
      (∀ p∈closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
        f p∈ball 0 (WholeBall.Seed0.calibrated.tau:ℝ) ∧ equation w z s h d (p,f p)=0) ∧
      ContinuousOn f (closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (WholeBall.Seed0.calibrated.r:ℝ)) :=
  WholeBall.Seed0.calibrated.analytic_graph WholeBall.Seed0.calibrated_passes _
    (fun _ _ _ _ => (joint_smooth w z s h d).contDiffAt) jac res

end QatlibOpenQuestions.MUB6.SeedAtlas.PhysicalNormalMap
