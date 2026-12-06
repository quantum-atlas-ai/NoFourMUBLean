module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericTangentOperator
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRelaxedBudget
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas
open WholeBall.Seed2
theorem audited_relaxed_budget : relaxedBudget.passes = true ∧ relaxedBudget.r = source.r ∧ relaxedBudget.budget = source.budget :=
  ⟨relaxed_budget_passes,relaxed_budget_radius,relaxed_budget_budget⟩
#check GenericQuadratic.generic_correction_bound
#check GenericQuadratic.matrix_directions
#check GenericQuadratic.calibrated_quadratic_difference
#check GenericQuadratic.spectral_upper
#check GenericTangentOperator.tangent_operator_bound
#print axioms audited_relaxed_budget
run_cmd do
  for decl in [``GenericQuadratic.generic_correction_bound,``GenericQuadratic.matrix_directions,
    ``GenericQuadratic.calibrated_quadratic_difference,``GenericQuadratic.spectral_upper,
    ``GenericTangentOperator.tangent_operator_bound,``audited_relaxed_budget] do
    for a in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas
