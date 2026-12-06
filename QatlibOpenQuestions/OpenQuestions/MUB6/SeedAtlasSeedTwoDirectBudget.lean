module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRelaxedBudget
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed2
/-- Direct bound for the full physical Jacobian, retaining the original r and phase budget.
The separate derivative theorem must bind directRate to the true projected map. -/
def directRate : ℚ := (49/10)*(1000001/1000000)*
  ((1001/1000)*source.r+(651/500)*source.r^2/2+(1000001/1000000)*(27/10000))
def directBudget : Bounds := { relaxedBudget with
  tau := 27/10000, c := directRate / source.r, d := 0, l3 := 0, a2 := 0, l3a := 0,
  t3 := 47/10, t4 := 92, l5 := 450 }
theorem direct_budget_passes : directBudget.passes = true := by decide +kernel
theorem direct_rate : directBudget.rate = directRate := by decide +kernel
theorem direct_radius : directBudget.r = source.r := rfl
theorem direct_budget : directBudget.budget = source.budget := rfl
#print axioms direct_budget_passes
run_cmd do
  for a in ← Lean.collectAxioms ``direct_budget_passes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed2
