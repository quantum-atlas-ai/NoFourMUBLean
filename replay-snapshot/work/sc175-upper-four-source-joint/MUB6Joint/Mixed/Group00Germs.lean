import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSideGerm
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2346
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2569
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2598
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2634
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Orientation SideGerm Trig Metric Filter
open scoped Topology
namespace MUB6Joint.MixedFourier.PilotGerms

/-- Equations, nonzero side determinant and the specified sign hold throughout a neighborhood of the source center. -/
def OrientedGerm (c : Side) (θ : Fin 4 → ℚ) (p : Fin 6 → ℚ) (positive : Bool) : Prop :=
  ∃ s : Parameter → Space, AnalyticAt ℝ s (rationalPoint θ) ∧
    s (rationalPoint θ) ∈ ball (rationalPoint p) c.ε ∧ equations (rationalPoint θ) (s (rationalPoint θ)) = 0 ∧
    ∀ᶠ u in 𝓝 (rationalPoint θ), s u ∈ ball (rationalPoint p) c.ε ∧ equations u (s u) = 0 ∧
      (sideMatrix (phase (s u))).det ≠ 0 ∧
        (if positive then 0 < (signature (sideMatrix (phase (s u)))).im else (signature (sideMatrix (phase (s u)))).im < 0)

private theorem checked_germ (c : Side) (θ : Fin 4 → ℚ) (p : Fin 6 → ℚ) (s t : AngleTable) (o : Bool)
    (hc : c.check = true) (tight : (SideGerm.tight c).check = true)
    (hs : anglesMatch s sideExponents p = true) (ht : anglesMatch t seedExponents θ = true)
    (hf : fitsResidual c s t = true) (hj : fitsTube c s = true)
    (hm : entryAnglesMatch s p = true) (ho : orientationCheck c s o = true) : OrientedGerm c θ p o := by
  obtain ⟨g, analytic, center, eqn, near⟩ := germ_in_tube c hc tight (rationalPoint θ) (rationalPoint p)
    (residual_contains c θ p s t hs ht hf) (tube_contains c p s hs hj)
  refine ⟨g, analytic, center, eqn, ?_⟩
  filter_upwards [near] with y hy
  exact ⟨hy.1, hy.2, orientation_in_ball c s p o hm ho (g y) (ball_subset_closedBall hy.1)⟩

section
open Record2346

/-- The published horizontal box of seed 2346 carries its signed analytic side solution. -/
theorem horizontal2346 : OrientedGerm horizontal horizontalTheta horizontalCenter true :=
  checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The published vertical box of seed 2346 carries its signed analytic side solution. -/
theorem vertical2346 : OrientedGerm vertical verticalTheta verticalCenter false :=
  checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end

section
open Record2569

/-- The published horizontal box of seed 2569 carries its signed analytic side solution. -/
theorem horizontal2569 : OrientedGerm horizontal horizontalTheta horizontalCenter true :=
  checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The published vertical box of seed 2569 carries its signed analytic side solution. -/
theorem vertical2569 : OrientedGerm vertical verticalTheta verticalCenter false :=
  checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end

section
open Record2598

/-- The published horizontal box of seed 2598 carries its signed analytic side solution. -/
theorem horizontal2598 : OrientedGerm horizontal horizontalTheta horizontalCenter true :=
  checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The published vertical box of seed 2598 carries its signed analytic side solution. -/
theorem vertical2598 : OrientedGerm vertical verticalTheta verticalCenter false :=
  checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end

section
open Record2634

/-- The published horizontal box of seed 2634 carries its signed analytic side solution. -/
theorem horizontal2634 : OrientedGerm horizontal horizontalTheta horizontalCenter true :=
  checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The published vertical box of seed 2634 carries its signed analytic side solution. -/
theorem vertical2634 : OrientedGerm vertical verticalTheta verticalCenter false :=
  checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end

#print axioms horizontal2346
#print axioms vertical2346
#print axioms horizontal2569
#print axioms vertical2569
#print axioms horizontal2598
#print axioms vertical2598
#print axioms horizontal2634
#print axioms vertical2634
run_cmd do
  for decl in #[``horizontal2346, ``vertical2346, ``horizontal2569, ``vertical2569, ``horizontal2598, ``vertical2598, ``horizontal2634, ``vertical2634] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier.PilotGerms
