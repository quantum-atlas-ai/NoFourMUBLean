module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedSideContraction
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Whole-ball correction, phase error, and analytic continuation
oq_supports: mub6
-/

@[expose] public section

open Metric Set Filter
open scoped Topology NNReal

namespace QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall

structure Bounds where
  r : ℚ
  budget : ℚ
  tau : ℚ
  u : ℚ
  x : ℚ
  beta : ℚ
  c : ℚ
  d : ℚ
  l3 : ℚ
  a2 : ℚ
  l3a : ℚ
  t3 : ℚ
  t4 : ℚ
  l5 : ℚ
  gapP : ℚ
  gapU : ℚ
deriving DecidableEq

def Bounds.residual (b : Bounds) : ℚ := b.t3*b.r^3/6 + b.t4*b.r^4/24 + b.l5*b.r^5/120

def Bounds.base (b : Bounds) : ℚ := b.u*b.r+b.beta*b.r^2/2

def Bounds.rate (b : Bounds) : ℚ :=
  b.c*b.r+b.a2*b.r^2/2+b.l3a*b.r^3/6 + (b.d+b.l3*b.x^2*b.base)*b.tau + b.l3*b.x^3*b.tau^2/2

def Bounds.direct (b : Bounds) : ℚ := b.beta*b.r^2/2+b.x*b.tau

def Bounds.error (b : Bounds) : ℚ := b.direct+b.gapP+b.r*b.gapU

/-- The strict scalar tests in the release's equations (7)–(8) and final stored-frame error. -/
def Bounds.passes (b : Bounds) : Bool := decide
  (0 < b.r ∧ 0 < b.tau ∧ 0 ≤ b.rate ∧ b.rate < 1 ∧
    b.residual + b.rate*b.tau < b.tau ∧ b.error < b.budget)

/-- Once the projected differential and residual satisfy the certified estimates, the closed
normal ball contains a unique zero.  The norm of E may be the actual Euclidean 21-coordinate norm. -/
theorem Bounds.unique_projected_zero (b : Bounds) (hb : b.passes = true)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : E → E) (J : E → E →L[ℝ] E)
    (deriv : ∀ z ∈ closedBall 0 (b.tau:ℝ), HasFDerivAt G (J z) z)
    (jac : ∀ z ∈ closedBall 0 (b.tau:ℝ), ‖ContinuousLinearMap.id ℝ E - J z‖ ≤ (b.rate:ℝ))
    (res : ‖G 0‖ ≤ (b.residual:ℝ)) :
    ∃! z, z ∈ closedBall 0 (b.tau:ℝ) ∧ G z = 0 := by
  simp only [Bounds.passes,decide_eq_true_eq] at hb
  obtain ⟨_,ht,hq0,hq,hself,_⟩ := hb
  let q : ℝ≥0 := ⟨(b.rate:ℝ), by exact_mod_cast hq0⟩
  have hr : 0 ≤ (b.tau:ℝ) := by exact_mod_cast ht.le
  have hrate : q < 1 := by change (b.rate:ℝ)<1; exact_mod_cast hq
  apply SeedSide.existsUnique_zero_of_jacobian_bound G J (ContinuousLinearMap.id ℝ E)
    (fun _ _ e => e) 0 (b.tau:ℝ) hr q hrate deriv
  · intro z hz
    have qeq : (q:ℝ) = (b.rate:ℝ) := rfl
    rw [qeq,ContinuousLinearMap.id_comp]
    exact jac z hz
  · have hs := (Rat.cast_lt (K:=ℝ)).mpr hself
    push_cast at hs
    change ‖G 0‖ + (b.rate:ℝ)*(b.tau:ℝ) ≤ (b.tau:ℝ)
    linarith only [res,hs]

/-- The true-frame direct bound, phase-center discrepancy, and frame discrepancy suffice to
give the source's radius for the stored phase array. -/
theorem Bounds.stored_phase_error (b : Bounds) (hb : b.passes = true)
    {E : Type*} [SeminormedAddCommGroup E] (q pExact pStored uExact uStored : E)
    (direct : ‖q-pExact-uExact‖ ≤ (b.direct:ℝ))
    (p : ‖pExact-pStored‖ ≤ (b.gapP:ℝ))
    (u : ‖uExact-uStored‖ ≤ (b.r*b.gapU:ℝ)) :
    ‖q-pStored-uStored‖ < (b.budget:ℝ) := by
  simp only [Bounds.passes,decide_eq_true_eq] at hb
  have err := (Rat.cast_lt (K:=ℝ)).mpr hb.2.2.2.2.2
  simp only [Bounds.error,Rat.cast_add,Rat.cast_mul] at err
  have eq : q-pStored-uStored = (q-pExact-uExact) + (pExact-pStored) + (uExact-uStored) := by abel
  rw [eq]
  exact lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add direct p)) u)) err

/-- Identity principle used to recover all thirty Gram equations from the local matched germ.
Continuity up to the boundary suffices for the closed parameter ball. -/
theorem vanished_germ_on_closed_ball {P F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : P → F) (r : ℝ) (hr : 0 < r) (germ : G =ᶠ[𝓝 0] 0)
    (analytic : AnalyticOnNhd ℝ G (ball 0 r)) (continuous : ContinuousOn G (closedBall 0 r)) :
    EqOn G 0 (closedBall 0 r) := by
  have h := analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0:P) r).isPreconnected (mem_ball_self hr) germ
  apply h.of_subset_closure continuous continuousOn_const ball_subset_closedBall
  rw [closure_ball (0:P) hr.ne']

end QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall
