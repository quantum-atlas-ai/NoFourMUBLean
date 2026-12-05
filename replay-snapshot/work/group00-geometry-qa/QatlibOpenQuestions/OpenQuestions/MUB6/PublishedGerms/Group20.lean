module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedGerms.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2758
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2759
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2760
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2761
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

namespace QatlibOpenQuestions.MUB6.SeedAtlas.PublishedGerms.Group20
open QatlibOpenQuestions.MUB6.SeedSide
open Center Neighborhood

section
open Trig.Record2758

/-- Physical analytic Hadamard completion near the original seed 2758 in its exact parameter chart. -/
theorem germ2758 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2758

end

section
open Trig.Record2759

/-- Physical analytic Hadamard completion near the original seed 2759 in its exact parameter chart. -/
theorem germ2759 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2759

end

section
open Trig.Record2760

/-- Physical analytic Hadamard completion near the original seed 2760 in its exact parameter chart. -/
theorem germ2760 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2760

end

section
open Trig.Record2761

/-- Physical analytic Hadamard completion near the original seed 2761 in its exact parameter chart. -/
theorem germ2761 : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl)
    (checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
      (tight_of_margin horizontal horizontal_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
      (tight_of_margin vertical vertical_checks (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms germ2761

end

run_cmd do
  for thm in #[``germ2758, ``germ2759, ``germ2760, ``germ2761] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.PublishedGerms.Group20
