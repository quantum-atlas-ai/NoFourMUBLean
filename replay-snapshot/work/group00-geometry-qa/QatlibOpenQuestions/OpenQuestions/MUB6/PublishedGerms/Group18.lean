module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedGerms.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2750
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2751
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2752
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2753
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

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedGerms.Group18
open QatlibOpenQuestions.MUB6.SeedSide
open Center Neighborhood

section
open Trig.Record2750

/-- Physical analytic Hadamard completion near the original seed 2750 in its exact parameter chart. -/
theorem germ2750 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2750

end

section
open Trig.Record2751

/-- Physical analytic Hadamard completion near the original seed 2751 in its exact parameter chart. -/
theorem germ2751 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2751

end

section
open Trig.Record2752

/-- Physical analytic Hadamard completion near the original seed 2752 in its exact parameter chart. -/
theorem germ2752 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2752

end

section
open Trig.Record2753

/-- Physical analytic Hadamard completion near the original seed 2753 in its exact parameter chart. -/
theorem germ2753 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2753

end

run_cmd do
  for thm in #[``germ2750, ``germ2751, ``germ2752, ``germ2753] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedGerms.Group18
