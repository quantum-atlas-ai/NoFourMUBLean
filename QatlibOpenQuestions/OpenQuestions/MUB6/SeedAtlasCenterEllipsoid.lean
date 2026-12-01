module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterNeighborhood
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedZeroFrame
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First source-frame ellipsoid with genuine side roots
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Neighborhood.Seed0

open QatlibOpenQuestions.MUB6.SeedSide
open QatlibOpenQuestions.MUB6.SeedAtlas.Center.Seed0
open QatlibOpenQuestions.MUB6.SeedAtlas.Orientation
open Metric

/-- The very same map θ₀ + Mth w as in the original seed record. -/
noncomputable def physicalSeed (w : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  rationalPoint horizontalTheta i + ∑ j, (originalFrame i j:ℝ)*w j

/-- Radius of a certified Euclidean parameter ball in the original frame. -/
noncomputable def smallRadius : ℝ := seedRadius/2

theorem radius_subdomain : 0<smallRadius ∧ smallRadius < (originalRadius:ℝ) := by
  have he : (0:ℚ) < (1/(2^113):ℚ) ∧ (1/(2^113):ℚ) < originalRadius := by decide +kernel
  have e : smallRadius = ((1/2^113:ℚ):ℝ) := by
    dsimp [smallRadius,seedRadius,seedDen]; push_cast; norm_num
  rw [e]
  exact ⟨by exact_mod_cast he.1,by exact_mod_cast he.2⟩

theorem physicalSeed_mem (w : Fin 4 → ℝ) (hw : Real.sqrt (∑ j, w j^2) ≤ smallRadius) :
    physicalSeed w ∈ closedBall (rationalPoint horizontalTheta) seedRadius := by
  have rb : 0 ≤ seedRadius := by unfold seedRadius seedDen; positivity
  rw [mem_closedBall,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg rb).mpr
  intro i
  have coord (j : Fin 4) : |w j|≤smallRadius := by
    apply le_trans _ hw; apply Real.abs_le_sqrt
    exact Finset.single_le_sum (f:=fun k => w k^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  change |physicalSeed w i-rationalPoint horizontalTheta i| ≤ seedRadius
  simp only [physicalSeed,add_sub_cancel_left]
  calc |∑ j, (originalFrame i j:ℝ)*w j| ≤ ∑ j, |(originalFrame i j:ℝ)*w j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(originalFrame i j:ℝ)| * smallRadius := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (coord j) (abs_nonneg _)
    _ ≤ 2*smallRadius := by
      rw [← Finset.sum_mul]; apply mul_le_mul_of_nonneg_right _ radius_subdomain.1.le
      exact_mod_cast frame_row_bound i
    _ = _ := by unfold smallRadius; ring

/-- Two uniquely oriented solutions at every real point of a certified subellipsoid
in the original coordinates, with the original horizontal and vertical completion blocks. -/
theorem ellipsoid_oriented_roots (w : Fin 4 → ℝ) (hw : Real.sqrt (∑ j, w j^2) ≤ smallRadius) :
    (∃! z, z ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧ equations (physicalSeed w) z=0 ∧
      (sideMatrix (phase z)).det ≠ 0 ∧ 0 < (signature (sideMatrix (phase z))).im) ∧
    (∃! z, z ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      equations (transposeSeed (physicalSeed w)) z=0 ∧ ((sideMatrix (phase z)).transpose).det ≠ 0 ∧
      (signature (sideMatrix (phase z))).im < 0) :=
  nearby_oriented_roots _ (physicalSeed_mem w hw)

end QatlibOpenQuestions.MUB6.SeedAtlas.Neighborhood.Seed0
