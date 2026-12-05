module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedGerms.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2770
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2771
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2772
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2773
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

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedGerms.Group23
open QatlibOpenQuestions.MUB6.SeedSide
open Center Neighborhood

section
open Trig.Record2770

/-- Physical analytic Hadamard completion near the original seed 2770 in its exact parameter chart. -/
theorem germ2770 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2770

end

section
open Trig.Record2771

/-- Physical analytic Hadamard completion near the original seed 2771 in its exact parameter chart. -/
theorem germ2771 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2771

end

section
open Trig.Record2772

/-- Physical analytic Hadamard completion near the original seed 2772 in its exact parameter chart. -/
theorem germ2772 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2772

end

section
open Trig.Record2773

/-- Physical analytic Hadamard completion near the original seed 2773 in its exact parameter chart. -/
theorem germ2773 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2773

end

run_cmd do
  for thm in #[``germ2770, ``germ2771, ``germ2772, ``germ2773] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedGerms.Group23
