module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Normal correction on the first published seed ellipsoid
oq_supports: mub6
-/

@[expose] public section

open Metric Set Filter
open scoped Topology ContDiff NNReal

namespace QatlibOpenQuestions.MUB6.SeedZeroEnvelope

/-- The exact binary64 radius of the first published seed. -/
def sourceRadius : ℚ := 3602879701896397 / 36028797018963968

/-- The exact binary64 phase budget of the same record. -/
def sourceBudget : ℚ := 5560695046782241 / 576460752303423488

/-- Outward rational bound on the published radius. -/
def radiusUpper : ℚ := 100001 / 1000000

/-- Radius of the correction in the 21 normal coordinates. -/
def correctionRadius : ℚ := 23 / 10000

/-- Phase displacement before horizontal center and tangent discrepancies are added. -/
def direct : ℚ := (1313 / 1000) * radiusUpper ^ 2 / 2 +
  (1 + 1 / 10^10) * correctionRadius

/-- Lipschitz bound on identity minus the projected Gram derivative throughout the tube. -/
def rate : ℚ := (29 / 10) * radiusUpper + 6 * (1 + 1 / 10^10) * direct +
  4 * (1 + 1 / 10^10) * ((1000001 / 1000000) * radiusUpper + direct) ^ 2

/-- Projected residual at the rational quadratic predictor, including its linear and quadratic defects. -/
def residual : ℚ := (8 / 5) * ((69 / 500000) * radiusUpper +
    (201 / 10^6) * radiusUpper ^ 2 / 2) +
  (43 / 10) * radiusUpper ^ 3 / 6 + 130 * radiusUpper ^ 4 / 24

/-- The rounded bounds pass both the strict self-map and stored phase tests at the source radius. -/
theorem scalar_checks :
    0 < sourceRadius ∧ sourceRadius ≤ radiusUpper ∧ 0 < correctionRadius ∧
    0 ≤ rate ∧ rate < 1 ∧ residual + rate * correctionRadius < correctionRadius ∧
    direct + 1 / 30000 + radiusUpper / 2^28 < sourceBudget := by
  decide +kernel

section Analysis

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An endomorphism within unit distance of the identity is invertible in finite dimension. -/
private theorem invertible_of_defect [FiniteDimensional ℝ E] (J : E →L[ℝ] E)
    (bound : ‖ContinuousLinearMap.id ℝ E - J‖ < 1) : J.IsInvertible := by
  have inj : Function.Injective J := by
    intro y z eq
    have hz : J (y - z) = 0 := by rw [map_sub, eq, sub_self]
    have le := (ContinuousLinearMap.id ℝ E - J).le_opNorm (y - z)
    simp only [sub_apply, ContinuousLinearMap.id_apply, hz, sub_zero] at le
    by_contra ne
    have pos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    exact (not_lt_of_ge le) (by simpa only [one_mul] using mul_lt_mul_of_pos_right bound pos)
  have hbij : Function.Bijective J :=
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

/-- Strict contraction gives a unique projected zero in the interior of the correction ball. -/
private theorem root_in_tube [CompleteSpace E] (G : E → E) (J : E → E →L[ℝ] E)
    (deriv : ∀ z ∈ closedBall 0 (correctionRadius : ℝ), HasFDerivAt G (J z) z)
    (bound : ∀ z ∈ closedBall 0 (correctionRadius : ℝ),
      ‖ContinuousLinearMap.id ℝ E - J z‖ ≤ (rate : ℝ))
    (small : ‖G 0‖ ≤ (residual : ℝ)) :
    ∃ z ∈ ball 0 (correctionRadius : ℝ), G z = 0 ∧
      ∀ y ∈ closedBall 0 (correctionRadius : ℝ), G y = 0 → z = y := by
  let S : Set E := closedBall 0 (correctionRadius : ℝ)
  let T : E → E := fun z => z - G z
  let q : ℝ≥0 := ⟨(rate : ℝ), by exact_mod_cast scalar_checks.2.2.2.1⟩
  have hq : q < 1 := by
    change (rate : ℝ) < 1
    exact_mod_cast scalar_checks.2.2.2.2.1
  have ht : (0 : ℝ) < correctionRadius := by exact_mod_cast scalar_checks.2.2.1
  have hs : (residual : ℝ) + q * (correctionRadius : ℝ) < correctionRadius := by
    change (residual : ℝ) + (rate : ℝ) * (correctionRadius : ℝ) < correctionRadius
    exact_mod_cast scalar_checks.2.2.2.2.2.1
  have zero_mem : (0 : E) ∈ S := mem_closedBall_self ht.le
  have lip : LipschitzOnWith q T S := by
    apply (convex_closedBall (0 : E) _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun z => ContinuousLinearMap.id ℝ E - J z)
    · exact fun z hz => ((hasFDerivAt_id z).sub (deriv z hz)).hasFDerivWithinAt
    · exact bound
  have into (y : E) (hy : y ∈ S) : T y ∈ ball 0 (correctionRadius : ℝ) := by
    have hy' : ‖y‖ ≤ (correctionRadius : ℝ) := by simpa [S, mem_closedBall, dist_zero_right] using hy
    have cmp := (lipschitzOnWith_iff_dist_le_mul.mp lip) y hy 0 zero_mem
    rw [dist_eq_norm, dist_zero_right] at cmp
    have at_zero : ‖T 0‖ = ‖G 0‖ := by simp [T]
    rw [mem_ball, dist_zero_right]
    calc
      ‖T y‖ ≤ ‖T y - T 0‖ + ‖T 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (q : ℝ) * (correctionRadius : ℝ) + (residual : ℝ) :=
        add_le_add (cmp.trans (mul_le_mul_of_nonneg_left hy' q.2)) (at_zero.le.trans small)
      _ < _ := by rwa [add_comm]
  have maps : MapsTo T S S := fun y hy => ball_subset_closedBall (into y hy)
  have contract : ContractingWith q (maps.restrict T S S) := ⟨hq, lip.mapsToRestrict maps⟩
  obtain ⟨z, hz, fixed, _⟩ := contract.exists_fixedPoint' isClosed_closedBall.isComplete
    maps zero_mem (edist_ne_top _ _)
  have hz0 : G z = 0 := by
    have he : z - G z = z := fixed.eq
    exact sub_eq_self.mp he
  refine ⟨z, fixed.eq ▸ into z hz, hz0, fun y hy hy0 => ?_⟩
  have cmp := (lipschitzOnWith_iff_dist_le_mul.mp lip) z hz y hy
  have hyfix : T y = y := by simp [T, hy0]
  rw [fixed.eq, hyfix] at cmp
  by_contra ne
  have pos : 0 < dist z y := dist_pos.mpr ne
  have qlt : (q : ℝ) < 1 := by exact_mod_cast hq
  exact (not_lt_of_ge cmp) (by simpa only [one_mul] using mul_lt_mul_of_pos_right qlt pos)

/-- Uniform strict margins permit a single analytic projected solution on the open parameter
ball. The same solution is continuous on the original closed ball, including its boundary. -/
theorem analytic_correction [CompleteSpace P] [CompleteSpace E] [FiniteDimensional ℝ E]
    (G : P × E → E) (J : P → E → E →L[ℝ] E)
    (smooth : ContDiff ℝ ω G)
    (deriv : ∀ w ∈ closedBall 0 (sourceRadius : ℝ), ∀ z ∈ closedBall 0 (correctionRadius : ℝ),
      HasFDerivAt (fun y => G (w, y)) (J w z) z)
    (bound : ∀ w ∈ closedBall 0 (sourceRadius : ℝ), ∀ z ∈ closedBall 0 (correctionRadius : ℝ),
      ‖ContinuousLinearMap.id ℝ E - J w z‖ ≤ (rate : ℝ))
    (small : ∀ w ∈ closedBall 0 (sourceRadius : ℝ), ‖G (w, 0)‖ ≤ (residual : ℝ)) :
    ∃ z : P → E, (∀ w ∈ closedBall 0 (sourceRadius : ℝ),
      z w ∈ ball 0 (correctionRadius : ℝ) ∧ G (w, z w) = 0 ∧
      ∀ y ∈ closedBall 0 (correctionRadius : ℝ), G (w, y) = 0 → z w = y) ∧
      AnalyticOnNhd ℝ z (ball 0 (sourceRadius : ℝ)) ∧
      ContinuousOn z (closedBall 0 (sourceRadius : ℝ)) := by
  classical
  let B : Set P := closedBall 0 (sourceRadius : ℝ)
  have root (w : P) (hw : w ∈ B) :=
    root_in_tube (fun y => G (w, y)) (J w) (deriv w hw) (bound w hw) (small w hw)
  let z (w : P) : E := if hw : w ∈ B then (root w hw).choose else 0
  have spec (w : P) (hw : w ∈ B) : z w ∈ ball 0 (correctionRadius : ℝ) ∧
      G (w, z w) = 0 ∧ ∀ y ∈ closedBall 0 (correctionRadius : ℝ), G (w, y) = 0 → z w = y := by
    simpa only [z, dite_eq_left hw] using (root w hw).choose_spec
  have local_rep (w : P) (hw : w ∈ B) :
      ∃ f : P → E, AnalyticAt ℝ f w ∧ f =ᶠ[𝓝[B] w] z := by
    have cd : ContDiffAt ℝ ω G (w, z w) := smooth.contDiffAt
    have order : (ω : ℕ∞ω) ≠ 0 := by decide
    have partialDeriv : fderiv ℝ G (w, z w) ∘L ContinuousLinearMap.inr ℝ P E = J w (z w) :=
      (((cd.differentiableAt order).hasFDerivAt).comp (z w)
        (hasFDerivAt_prodMk_right w (z w))).unique (deriv w hw _ (ball_subset_closedBall (spec w hw).1))
    have inv : (fderiv ℝ G (w, z w) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible := by
      rw [partialDeriv]
      have rlt : (rate : ℝ) < 1 := by exact_mod_cast scalar_checks.2.2.2.2.1
      exact invertible_of_defect _ ((bound w hw _ (ball_subset_closedBall (spec w hw).1)).trans_lt rlt)
    let f := cd.implicitFunction order inv
    have fa : AnalyticAt ℝ f w := (cd.contDiffAt_implicitFunction order inv).analyticAt
    have fw : f w = z w := cd.implicitFunction_apply_self order inv
    have fm : f w ∈ ball 0 (correctionRadius : ℝ) := fw.symm ▸ (spec w hw).1
    have fnear : ∀ᶠ v in 𝓝 w, f v ∈ ball 0 (correctionRadius : ℝ) :=
      fa.continuousAt.tendsto (isOpen_ball.mem_nhds fm)
    have feq : ∀ᶠ v in 𝓝 w, G (v, f v) = 0 := by
      simpa only [f, (spec w hw).2.1] using cd.eventually_apply_implicitFunction order inv
    refine ⟨f, fa, ?_⟩
    apply eventuallyEq_nhdsWithin_iff.mpr
    filter_upwards [fnear, feq] with v vin veq vb
    exact ((spec v vb).2.2 _ (ball_subset_closedBall vin) veq).symm
  refine ⟨z, spec, ?_, ?_⟩
  · intro w hw
    obtain ⟨f, fa, fe⟩ := local_rep w (ball_subset_closedBall hw)
    have hB : B ∈ 𝓝 w := mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall
    exact fa.congr (nhdsWithin_eq_nhds.mpr hB ▸ fe)
  · intro w hw
    obtain ⟨f, fa, fe⟩ := local_rep w hw
    exact fa.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem fe.symm hw

/-- An analytic residual that vanishes near the center vanishes up to the original boundary. -/
theorem extend_center_identity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : P → F) (germ : g =ᶠ[𝓝 0] 0)
    (analytic : AnalyticOnNhd ℝ g (ball 0 (sourceRadius : ℝ)))
    (continuous : ContinuousOn g (closedBall 0 (sourceRadius : ℝ))) :
    EqOn g 0 (closedBall 0 (sourceRadius : ℝ)) := by
  have hr : (0 : ℝ) < sourceRadius := by exact_mod_cast scalar_checks.1
  have eq := analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : P) _).isPreconnected (mem_ball_self hr) germ
  apply eq.of_subset_closure continuous continuousOn_const ball_subset_closedBall
  rw [closure_ball (0 : P) hr.ne']

/-- The projected branch agrees with the local physical branch and consequently
solves the full analytic residual throughout the published closed ball. -/
theorem corrected_full_residual [CompleteSpace P] [CompleteSpace E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : P × E → E) (J : P → E → E →L[ℝ] E) (full : P × E → F)
    (smooth : ContDiff ℝ ω G) (fullSmooth : ContDiff ℝ ω full)
    (deriv : ∀ w ∈ closedBall 0 (sourceRadius : ℝ), ∀ z ∈ closedBall 0 (correctionRadius : ℝ),
      HasFDerivAt (fun y => G (w, y)) (J w z) z)
    (bound : ∀ w ∈ closedBall 0 (sourceRadius : ℝ), ∀ z ∈ closedBall 0 (correctionRadius : ℝ),
      ‖ContinuousLinearMap.id ℝ E - J w z‖ ≤ (rate : ℝ))
    (small : ∀ w ∈ closedBall 0 (sourceRadius : ℝ), ‖G (w, 0)‖ ≤ (residual : ℝ))
    (localRoot : P → E) (local_eq : ∀ᶠ w in 𝓝 (0 : P),
      localRoot w ∈ closedBall 0 (correctionRadius : ℝ) ∧
      G (w, localRoot w) = 0 ∧ full (w, localRoot w) = 0) :
    ∃ z : P → E, ∀ w ∈ closedBall 0 (sourceRadius : ℝ),
      z w ∈ ball 0 (correctionRadius : ℝ) ∧ full (w, z w) = 0 := by
  obtain ⟨z, hz, ha, hc⟩ := analytic_correction G J smooth deriv bound small
  have hr : (0 : ℝ) < sourceRadius := by exact_mod_cast scalar_checks.1
  have germ : (fun w => full (w, z w)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [local_eq, isOpen_ball.mem_nhds (mem_ball_self hr : (0 : P) ∈ ball 0 _)]
      with w hlocal hw
    rw [(hz w (ball_subset_closedBall hw)).2.2 _ hlocal.1 hlocal.2.1]
    exact hlocal.2.2
  have analytic : AnalyticOnNhd ℝ (fun w => full (w, z w)) (ball 0 (sourceRadius : ℝ)) := by
    intro w hw
    exact fullSmooth.contDiffAt.analyticAt.comp (analyticAt_id.prod (ha w hw))
  have continuous : ContinuousOn (fun w => full (w, z w)) (closedBall 0 (sourceRadius : ℝ)) :=
    fullSmooth.continuous.comp_continuousOn (continuousOn_id.prodMk hc)
  have eq := extend_center_identity _ germ analytic continuous
  exact ⟨z, fun w hw => ⟨(hz w hw).1, eq hw⟩⟩

end Analysis

/-- A quadratic prediction and the normal correction fit in the published stored phase budget
once the center and the rational tangent are compared in the same horizontal gauge. -/
theorem stored_envelope {F : Type*} [SeminormedAddCommGroup F]
    (Q P₀ Pstored U₀ Ustored : F)
    (corrected : ‖Q - P₀ - U₀‖ ≤ (direct : ℝ))
    (center : ‖P₀ - Pstored‖ ≤ 1 / 30000)
    (tangent : ‖U₀ - Ustored‖ ≤ (radiusUpper : ℝ) / 2^28) :
    ‖Q - Pstored - Ustored‖ < (sourceBudget : ℝ) := by
  have split : Q - Pstored - Ustored = (Q - P₀ - U₀) + (P₀ - Pstored) + (U₀ - Ustored) := by
    abel
  rw [split]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add corrected center)) tangent)).trans_lt ?_
  have allowed := (Rat.cast_lt (K := ℝ)).mpr scalar_checks.2.2.2.2.2.2
  push_cast at allowed
  exact allowed

end QatlibOpenQuestions.MUB6.SeedZeroEnvelope
