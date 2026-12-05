module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedSideContraction
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterPilot
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Lean.Util.CollectAxioms

/-!
# From interval membership to a unique solution of the six side equations
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
open scoped Matrix NNReal
open QatlibOpenQuestions.MUB6.SeedAtlas.Center
namespace QatlibOpenQuestions.MUB6.SeedSide

abbrev Space := Fin 6 → ℝ

/-- The ordinary induced sup norm of a real matrix acting on the six phases. -/
private theorem row_bound (M : Matrix (Fin 6) (Fin 6) ℝ) (s : ℝ) (hs : 0 ≤ s)
    (rows : ∀ i, (∑ j, |M i j|) ≤ s) (x : Space) : ‖M *ᵥ x‖ ≤ s * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hs (norm_nonneg x))).mpr
  intro i
  change |∑ j, M i j * x j| ≤ _
  calc
    _ ≤ ∑ j, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * ‖x‖ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ = (∑ j, |M i j|) * ‖x‖ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (rows i) (norm_nonneg _)

/-- Entries of the genuine derivative of the trigonometric system. -/
noncomputable def derivativeEntries (z : Space) : Matrix (Fin 6) (Fin 6) ℝ :=
  (jacobian z).toLinearMap.toMatrix'

theorem angleRow_apply {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) :
    angleRow a x = ∑ j, (a j : ℝ) * x j := by
  simp [angleRow]

/-- One coordinate of the true derivative, in the row and column order of
the captured six-by-six tube matrix. -/
theorem derivativeEntries_apply (z : Space) (i j : Fin 6) :
    derivativeEntries z i j = ∑ k : Fin 3,
      (if i.val < 3 then -Real.sin (angleRow (sideExponents (pairIndex i) k) z)
       else Real.cos (angleRow (sideExponents (pairIndex i) k) z)) *
        (sideExponents (pairIndex i) k j : ℝ) := by
  change (jacobian z (Pi.single j 1)) i = _
  by_cases hi : i.val < 3 <;> simp [jacobian, hi, angleRow_apply, Pi.single_apply, mul_ite]

/-- The consumed assumptions are exactly containment of the true residual and
the true Jacobian on the whole source ball in their scaled integer boxes. -/
theorem unique_zero_of_side_intervals (c : Side) (hc : c.check = true)
    (θ : Fin 4 → ℝ) (p : Space)
    (hf : ∀ k, (c.f k).Contains (c.df * equations θ p k))
    (hj : ∀ z ∈ closedBall p c.ε, ∀ i j,
      (c.j i j).Contains (c.dj * derivativeEntries z i j)) :
    ∃! z, z ∈ closedBall p c.ε ∧ equations θ z = 0 := by
  have hrad : 0 < c.ε := by
    have h := hc
    simp only [Side.check, decide_eq_true_eq] at h
    exact one_div_pos.mpr (by exact_mod_cast h.2.2.2.2.2.1)
  have atCenter := c.bounds hc _ _ hf (hj p (mem_closedBall_self hrad.le))
  obtain ⟨hb, hq, hq1, _, hm, hF, _⟩ := atCenter
  let Y : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap c.Y.mulVecLin
  apply side_zero_of_bounds θ Y p c.ε hrad.le ⟨c.q, hq⟩ (show c.q < 1 from hq1)
  · intro z hz
    have rows := (c.bounds hc _ _ hf (hj z hz)).2.2.2.2.2.2
    apply ContinuousLinearMap.opNorm_le_bound _ hq
    intro x
    have e : (1 - c.Y * derivativeEntries z) *ᵥ x = x - Y (jacobian z x) := by
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, derivativeEntries, LinearMap.toMatrix'_mulVec]
      rfl
    change ‖x - Y (jacobian z x)‖ ≤ c.q * ‖x‖
    rw [← e]
    exact row_bound _ _ hq rows x
  · apply le_trans _ hm.le
    exact add_le_add_left ((pi_norm_le_iff_of_nonneg hb).mpr fun i => hF i) _

noncomputable def rationalPoint {n : ℕ} (x : Fin n → ℚ) : Fin n → ℝ := fun i => (x i : ℝ)

theorem seed_zero_check (v : Bool) :
    (if v then Seed0.vertical else Seed0.horizontal).check = true := by
  cases v
  · exact Seed0.horizontal_checks
  · exact Seed0.vertical_checks

/-- Specialize the interval theorem to both actual seed-zero data records. -/
theorem seed_zero_side (v : Bool) :
    (let c := if v then Seed0.vertical else Seed0.horizontal
     let θ := rationalPoint (if v then Seed0.verticalTheta else Seed0.horizontalTheta)
     let p := rationalPoint (if v then Seed0.verticalCenter else Seed0.horizontalCenter)
     (∀ k, (c.f k).Contains (c.df * equations θ p k)) →
       (∀ z ∈ closedBall p c.ε, ∀ i j,
         (c.j i j).Contains (c.dj * derivativeEntries z i j)) →
       ∃! z, z ∈ closedBall p c.ε ∧ equations θ z = 0) := by
  dsimp only
  intro hF hJ
  exact unique_zero_of_side_intervals _ (seed_zero_check v) _ _ hF hJ

run_cmd
  for ax in (← Lean.collectAxioms ``seed_zero_side) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in the original seed-zero side consumer"

end QatlibOpenQuestions.MUB6.SeedSide
