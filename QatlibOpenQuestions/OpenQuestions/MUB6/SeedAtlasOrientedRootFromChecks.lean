module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterOrientation

/-!
# A single finite-certificate consumer for original oriented side-equation roots
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Orientation

open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas.Center
open QatlibOpenQuestions.MUB6.SeedAtlas.Trig Metric

/-- Binding the exact source angles, finite interval computations and orientation to
the actual trigonometric equation gives the unique root of the supplied source box. -/
theorem checked_oriented_root (c : Side) (θ : Fin 4 → ℚ) (p : Fin 6 → ℚ)
    (s t : AngleTable) (positive : Bool) (hc : c.check = true)
    (hs : anglesMatch s sideExponents p = true) (ht : anglesMatch t seedExponents θ = true)
    (hf : fitsResidual c s t = true) (hj : fitsTube c s = true)
    (hm : entryAnglesMatch s p = true) (ho : orientationCheck c s positive = true) :
    ∃! z, z ∈ closedBall (rationalPoint p) c.ε ∧ equations (rationalPoint θ) z = 0 ∧
      (sideMatrix (phase z)).det ≠ 0 ∧
      (if positive then 0 < (signature (sideMatrix (phase z))).im
       else (signature (sideMatrix (phase z))).im < 0) := by
  have ex := unique_zero_of_side_intervals c hc (rationalPoint θ) (rationalPoint p)
    (residual_contains c θ p s t hs ht hf) (tube_contains c p s hs hj)
  obtain ⟨z,⟨hz,hz0⟩,hu⟩ := ex
  exact ⟨z,⟨hz,hz0,orientation_in_ball c s p positive hm ho z hz⟩,fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩

end QatlibOpenQuestions.MUB6.SeedAtlas.Orientation
