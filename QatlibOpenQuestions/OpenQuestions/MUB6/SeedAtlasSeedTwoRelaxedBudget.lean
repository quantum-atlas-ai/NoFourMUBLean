module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoGaugeBudget
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed2
/-- A candidate scalar budget that widens the normal correction radius while preserving
the release's external parameter radius and phase error budget. Analytic inequalities
for this budget must be proved independently. -/
def relaxedBudget : Bounds := { gaugeBudget with
  u := 1001/1000
  x := 1000001/1000000
  beta := 651/500
  tau := 1/500
  t3 := 16/5
  t4 := 120
  l5 := 600
  c := 3
  d := 7
  l3 := 10
  a2 := 20
  l3a := 60
  gapP := 1/7500
  gapU := 1/4000
}
theorem relaxed_budget_passes : relaxedBudget.passes = true := by decide +kernel
theorem relaxed_budget_radius : relaxedBudget.r = source.r := rfl
theorem relaxed_budget_budget : relaxedBudget.budget = source.budget := rfl
#print axioms relaxed_budget_passes
run_cmd do
  for a in ← Lean.collectAxioms ``relaxed_budget_passes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed2
