module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoScalars
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed2

/-- Preserve the original analytic bounds and published radius/budget, but
allow larger independently certifiable center and tangent gaps. The actual
analytic derivative and tangent inequalities still need their own proofs. -/
def gaugeBudget : Bounds :=
  { source with gapP := 1/7500, gapU := 1/4000 }

theorem gauge_budget_passes : gaugeBudget.passes = true := by decide +kernel
theorem gauge_budget_radius : gaugeBudget.r = source.r := rfl
theorem gauge_budget_budget : gaugeBudget.budget = source.budget := rfl

#print axioms gauge_budget_passes
run_cmd do
  for ax in ← Lean.collectAxioms ``gauge_budget_passes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed2
