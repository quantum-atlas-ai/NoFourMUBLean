module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003SourceData
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed3
/-- Direct bound for the full physical Jacobian, retaining the original r and phase budget.
The separate derivative theorem must bind directRate to the true projected map. -/
def directRate : ℚ := ((987/200))*((10000000001/10000000000))*
  (((1001/1000))*source.r+((699/500))*source.r^2/2+((10000000001/10000000000))*((1381/1000000)))
def directBudget : Bounds := { source with
  u := (1001/1000), x := (10000000001/10000000000), beta := (699/500), tau := (1381/1000000),
  c := directRate/source.r, d := 0, l3 := 0, a2 := 0, l3a := 0,
  t3 := (327/100), t4 := (473/100), l5 := (469/1),
  gapP := (1/7500), gapU := (1/4000) }
theorem direct_budget_passes : directBudget.passes = true := by decide +kernel
theorem direct_rate : directBudget.rate = directRate := by decide +kernel
theorem direct_radius : directBudget.r = source.r := rfl
theorem direct_budget : directBudget.budget = source.budget := rfl
#print axioms direct_budget_passes
run_cmd do
  for a in ← Lean.collectAxioms ``direct_budget_passes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed3
