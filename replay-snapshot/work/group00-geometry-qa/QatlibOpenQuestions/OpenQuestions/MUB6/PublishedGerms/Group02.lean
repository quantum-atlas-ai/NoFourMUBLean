module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedGerms.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2666
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2669
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2670
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2671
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

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedGerms.Group02
open QatlibOpenQuestions.MUB6.SeedSide
open Center Neighborhood

section
open Trig.Record2666

/-- Physical analytic Hadamard completion near the original seed 2666 in its exact parameter chart. -/
theorem germ2666 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2666

end

section
open Trig.Record2669

/-- Physical analytic Hadamard completion near the original seed 2669 in its exact parameter chart. -/
theorem germ2669 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2669

end

section
open Trig.Record2670

/-- Physical analytic Hadamard completion near the original seed 2670 in its exact parameter chart. -/
theorem germ2670 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2670

end

section
open Trig.Record2671

/-- Physical analytic Hadamard completion near the original seed 2671 in its exact parameter chart. -/
theorem germ2671 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2671

end

run_cmd do
  for thm in #[``germ2666, ``germ2669, ``germ2670, ``germ2671] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedGerms.Group02
