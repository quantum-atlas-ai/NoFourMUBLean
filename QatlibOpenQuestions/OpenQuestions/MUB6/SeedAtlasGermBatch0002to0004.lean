module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericGerm
public import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Batch0002to0004
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericGerm.Record0002
open QatlibOpenQuestions.MUB6.SeedSide
open Center Orientation SideGerm Trig.Record0002

theorem horizontal_germ : OrientedGerm horizontal horizontalTheta horizontalCenter true :=
  checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem vertical_germ : OrientedGerm vertical verticalTheta verticalCenter false :=
  checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem physical_germ : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl) horizontal_germ vertical_germ

#print axioms physical_germ
run_cmd do
  for decl in #[``horizontal_germ, ``vertical_germ, ``physical_germ] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericGerm.Record0002

namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericGerm.Record0003
open QatlibOpenQuestions.MUB6.SeedSide
open Center Orientation SideGerm Trig.Record0003

theorem horizontal_germ : OrientedGerm horizontal horizontalTheta horizontalCenter true :=
  checked_germ horizontal horizontalTheta horizontalCenter horizontalSide horizontalSeed true horizontal_checks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem vertical_germ : OrientedGerm vertical verticalTheta verticalCenter false :=
  checked_germ vertical verticalTheta verticalCenter verticalSide verticalSeed false vertical_checks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem physical_germ : PhysicalGerm horizontal vertical horizontalTheta horizontalCenter verticalCenter :=
  join_germs (θ' := verticalTheta) (by funext k; fin_cases k <;> rfl) horizontal_germ vertical_germ

#print axioms physical_germ
run_cmd do
  for decl in #[``horizontal_germ, ``vertical_germ, ``physical_germ] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericGerm.Record0003
