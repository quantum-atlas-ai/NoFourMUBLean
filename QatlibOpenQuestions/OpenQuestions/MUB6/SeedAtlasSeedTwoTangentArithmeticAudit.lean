module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoTangentData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoTangentGap
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoTangentResidual
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericHigherJets
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas
open FirstTangent.Seed2
#check source_integer_binding
#check source_frame_binding
#check source_u_binding
#check source_raw_binding
#check tRes_check
#check tRes_square
#check source_tangent_gap
#check source_residual_bound
#check HigherJets.generic_fourth_at_center
#check HigherJets.generic_fifth_on_interval
run_cmd do
  for decl in [``source_integer_binding,``source_frame_binding,``source_u_binding,
      ``source_raw_binding,``tRes_check,``tRes_square,``source_tangent_gap,``source_residual_bound,
      ``HigherJets.generic_mixed_operator,``HigherJets.generic_fourth_at_center,``HigherJets.generic_fifth_on_interval] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas
