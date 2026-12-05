module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedGerms.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2754
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2755
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2756
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2757
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-! Physical analytic completions of the original Fourier charts.
oq_supports: mub6
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedGerms.Group19
open QatlibOpenQuestions.MUB6.SeedSide
open Center Neighborhood

section
open Trig.Record2754

/-- Physical analytic Hadamard completion near the original seed 2754 in its exact parameter chart. -/
theorem germ2754 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2754

end

section
open Trig.Record2755

/-- Physical analytic Hadamard completion near the original seed 2755 in its exact parameter chart. -/
theorem germ2755 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2755

end

section
open Trig.Record2756

/-- Physical analytic Hadamard completion near the original seed 2756 in its exact parameter chart. -/
theorem germ2756 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2756

end

section
open Trig.Record2757

/-- Physical analytic Hadamard completion near the original seed 2757 in its exact parameter chart. -/
theorem germ2757 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2757

end

run_cmd do
  for thm in #[``germ2754, ``germ2755, ``germ2756, ``germ2757] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedGerms.Group19
