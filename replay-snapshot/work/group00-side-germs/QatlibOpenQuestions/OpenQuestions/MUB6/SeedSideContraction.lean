module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Linarith

/-!
oq_supports: mub6

# Existence of the zero in a seed's side-equation box

The source checker centres a closed sup-norm ball at a dyadic point. A
uniform Jacobian bound and the residual at that point imply existence of a
zero in the entire ball. In dimension six the default norm on `Fin 6 → ℝ`
is precisely the sup norm of the source test.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Metric Set
open scoped NNReal

namespace QatlibOpenQuestions.MUB6.SeedSide

/-- An exact version of the closed-box Newton test used for the six real
side equations. The existence of a zero is a conclusion. -/
theorem existsUnique_zero_of_jacobian_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (J : E → E →L[ℝ] E) (Y : E →L[ℝ] E) (hY : Function.Injective Y)
    (c : E) (r : ℝ) (hr : 0 ≤ r) (q : ℝ≥0) (hq : q < 1)
    (hF : ∀ z ∈ closedBall c r, HasFDerivAt F (J z) z)
    (hJ : ∀ z ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ E - Y.comp (J z)‖ ≤ q)
    (hres : ‖Y (F c)‖ + q * r ≤ r) :
    ∃! z, z ∈ closedBall c r ∧ F z = 0 := by
  let T : E → E := fun z => z - Y (F z)
  let S := closedBall c r
  have hc : c ∈ S := mem_closedBall_self hr
  have lip : LipschitzOnWith q T S := by
    apply (convex_closedBall c r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun z => ContinuousLinearMap.id ℝ E - Y.comp (J z))
    · intro z hz
      exact ((hasFDerivAt_id z).sub (Y.hasFDerivAt.comp z (hF z hz))).hasFDerivWithinAt
    · intro z hz
      exact hJ z hz
  have residual : dist (T c) c = ‖Y (F c)‖ := by
    simp [T]
  have maps : MapsTo T S S := by
    intro z hz
    calc
      dist (T z) c ≤ dist (T z) (T c) + dist (T c) c := dist_triangle _ _ _
      _ ≤ (q : ℝ) * r + ‖Y (F c)‖ := by
        rw [residual]
        exact add_le_add_left ((lip.dist_le_mul z hz c hc).trans
          (mul_le_mul_of_nonneg_left hz q.coe_nonneg)) _
      _ ≤ r := by linarith
  have contract : ContractingWith q (maps.restrict T S S) := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    exact lip.dist_le_mul x x.property y y.property
  obtain ⟨z, hz, hfixed, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete maps contract hc (edist_ne_top _ _)
  have ze : F z = 0 := by
    apply hY
    rw [map_zero]
    change z - Y (F z) = z at hfixed
    exact sub_eq_self.mp hfixed
  refine ⟨z, ⟨hz, ze⟩, ?_⟩
  rintro w ⟨hw, hzero⟩
  have hTw : T w = w := by simp [T, hzero]
  have hdist := lip.dist_le_mul w hw z hz
  rw [hTw, hfixed.eq] at hdist
  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
  exact dist_le_zero.mp (by nlinarith [show 0 ≤ dist w z from dist_nonneg])

/-- For square finite-dimensional systems the same norm test also proves that
the preconditioner is injective. In particular, the source's six real side
equations need no independent determinant certificate for this preconditioner. -/
theorem existsUnique_zero_finite
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (F : E → E) (J : E → E →L[ℝ] E) (Y : E →L[ℝ] E)
    (c : E) (r : ℝ) (hr : 0 ≤ r) (q : ℝ≥0) (hq : q < 1)
    (hF : ∀ z ∈ closedBall c r, HasFDerivAt F (J z) z)
    (hJ : ∀ z ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ E - Y.comp (J z)‖ ≤ q)
    (hres : ‖Y (F c)‖ + q * r ≤ r) :
    ∃! z, z ∈ closedBall c r ∧ F z = 0 := by
  let L := Y.comp (J c)
  have hL : Function.Injective L := by
    intro x y hxy
    have hdiff : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hn := (ContinuousLinearMap.id ℝ E - L).le_opNorm (x - y)
    rw [sub_apply, ContinuousLinearMap.id_apply, hdiff, sub_zero] at hn
    have hb := hn.trans (mul_le_mul_of_nonneg_right (hJ c (mem_closedBall_self hr))
      (norm_nonneg (x - y)))
    have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
    have hz : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hLs : Function.Surjective L := LinearMap.injective_iff_surjective.mp
    (show Function.Injective L.toLinearMap from hL)
  have hYs : Function.Surjective Y := by
    intro y
    obtain ⟨x, hx⟩ := hLs y
    exact ⟨J c x, hx⟩
  exact existsUnique_zero_of_jacobian_bound F J Y
    (LinearMap.injective_iff_surjective.mpr (show Function.Surjective Y.toLinearMap from hYs))
    c r hr q hq hF hJ hres

/-- The three pairs of rows in the dephased 3×3 side and seed blocks, in the
order used by the published solver. Each entry is a real linear angle. -/
noncomputable def angleRow {n : ℕ} (a : Fin n → ℤ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j, (a j : ℝ) • ContinuousLinearMap.proj j

def sideExponents : Fin 3 → Fin 3 → Fin 6 → ℤ :=
  ![![![-1,0,0,0,0,0], ![0,-1,0,0,0,0], ![0,0,-1,0,0,0]],
    ![![0,0,0,-1,0,0], ![0,0,0,0,-1,0], ![0,0,0,0,0,-1]],
    ![![1,0,0,-1,0,0], ![0,1,0,0,-1,0], ![0,0,1,0,0,-1]]]

def seedExponents : Fin 3 → Fin 3 → Fin 4 → ℤ :=
  ![![![0,0,0,0], ![-1,0,0,0], ![0,-1,0,0]],
    ![![0,0,0,0], ![0,0,-1,0], ![0,0,0,-1]],
    ![![0,0,0,0], ![1,0,-1,0], ![0,1,0,-1]]]

def pairIndex (i : Fin 6) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Real rows first and imaginary rows second, as in upstream 'side_f_j'. -/
noncomputable def equations (θ : Fin 4 → ℝ) (x : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  let part := if i.val < 3 then Real.cos else Real.sin
  ∑ j, (part (angleRow (sideExponents (pairIndex i) j) x) +
    part (angleRow (seedExponents (pairIndex i) j) θ))

noncomputable def jacobian (x : Fin 6 → ℝ) : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ j : Fin 3,
    let L := angleRow (sideExponents (pairIndex i) j)
    (if i.val < 3 then -Real.sin (L x) else Real.cos (L x)) • L

theorem hasFDerivAt_equations (θ : Fin 4 → ℝ) (x : Fin 6 → ℝ) :
    HasFDerivAt (equations θ) (jacobian x) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  unfold equations
  apply HasFDerivAt.fun_sum
  intro j _
  let L := angleRow (sideExponents (pairIndex i) j)
  let t := angleRow (seedExponents (pairIndex i) j) θ
  by_cases hi : i.val < 3
  · simpa only [ite_eq_left hi] using ((L.hasFDerivAt (x := x)).cos.add_const (Real.cos t))
  · simpa only [ite_eq_right hi] using ((L.hasFDerivAt (x := x)).sin.add_const (Real.sin t))

/-- The two numerical bounds now apply directly to the published six nonlinear
equations. The same statement is used for both choices of the four seed angles. -/
theorem side_zero_of_bounds (θ : Fin 4 → ℝ)
    (Y : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) (c : Fin 6 → ℝ)
    (r : ℝ) (hr : 0 ≤ r) (q : ℝ≥0) (hq : q < 1)
    (hJ : ∀ z ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ _ - Y.comp (jacobian z)‖ ≤ q)
    (hres : ‖Y (equations θ c)‖ + q * r ≤ r) :
    ∃! z, z ∈ closedBall c r ∧ equations θ z = 0 :=
  existsUnique_zero_finite _ _ Y c r hr q hq (fun z _ => hasFDerivAt_equations θ z) hJ hres

run_cmd
  for ax in (← Lean.collectAxioms ``side_zero_of_bounds) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in the six side equations"

end QatlibOpenQuestions.MUB6.SeedSide
