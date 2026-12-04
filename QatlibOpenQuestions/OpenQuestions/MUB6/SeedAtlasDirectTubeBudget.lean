module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstPredictorScalars
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# The direct normal-variation budget on the original first-seed parameter radius
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open scoped NNReal
namespace QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed0.DirectTube

def tube : ℚ := 7/2500
def cubic : ℚ := 16/5

/-- The direct Gram Jacobian difference is bounded by 28/5 times the two phase lengths. -/
def rate : ℚ := (28/5)*calibrated.x*
  (calibrated.u*calibrated.r + calibrated.beta*calibrated.r^2/2 + calibrated.x*tube)

def residual : ℚ := cubic*calibrated.r^3/6 + calibrated.t4*calibrated.r^4/24 +
  calibrated.l5*calibrated.r^5/120

def storedError : ℚ := calibrated.beta*calibrated.r^2/2 + calibrated.x*tube +
  calibrated.gapP + calibrated.r*calibrated.gapU

/-- Exact rational margins on the released radius and phase allowance. -/
theorem margins : 0 < tube ∧ 0 ≤ rate ∧ rate < 613/1000 ∧
    5/100000 < tube - residual - rate*tube ∧ 9/100000 < calibrated.budget-storedError := by
  decide +kernel

/-- The 21-dimensional application takes precisely these two genuine uniform estimates. -/
theorem unique_normal_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : E → E) (J : E → E →L[ℝ] E)
    (deriv : ∀ z ∈ Metric.closedBall 0 (tube:ℝ), HasFDerivAt G (J z) z)
    (jac : ∀ z ∈ Metric.closedBall 0 (tube:ℝ), ‖ContinuousLinearMap.id ℝ E-J z‖ ≤ (rate:ℝ))
    (res : ‖G 0‖ ≤ (residual:ℝ)) :
    ∃! z, z ∈ Metric.closedBall 0 (tube:ℝ) ∧ G z=0 := by
  obtain ⟨ht,hr0,hr,hs,_⟩ := margins
  let q : ℝ≥0 := ⟨(rate:ℝ),by exact_mod_cast hr0⟩
  have ht0 : 0 ≤ (tube:ℝ) := by exact_mod_cast ht.le
  have h1 : rate < 1 := hr.trans (by norm_num)
  have hq : q < 1 := by change (rate:ℝ) < 1; exact_mod_cast h1
  apply SeedSide.existsUnique_zero_of_jacobian_bound G J (ContinuousLinearMap.id ℝ E)
    (fun _ _ e => e) 0 (tube:ℝ) ht0 q hq deriv
  · intro z hz
    rw [show (q:ℝ)=(rate:ℝ) from rfl,ContinuousLinearMap.id_comp]
    exact jac z hz
  · have ht' := (Rat.cast_lt (K:=ℝ)).mpr hs
    push_cast at ht'
    change ‖G 0‖ + (rate:ℝ)*(tube:ℝ) ≤ (tube:ℝ)
    linarith only [res,ht']

#print axioms unique_normal_zero
run_cmd do
  for ax in ← Lean.collectAxioms ``unique_normal_zero do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed0.DirectTube
