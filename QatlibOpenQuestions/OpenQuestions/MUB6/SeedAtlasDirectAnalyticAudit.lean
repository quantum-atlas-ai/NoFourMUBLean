module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericSpectralDefect
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericJacobianBox
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericDirectDerivative
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoTangentBinding
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoDirectBudget
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoDirectBoxRational
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericHigherJetsStrong
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas
run_cmd do
  for decl in [``GenericSpectralDefect.spectral_operator, ``GenericJacobianBox.physical_entry_error, ``DirectDifference.generic_normalized_derivative, ``FirstTangent.Seed2.source_tangent_binding, ``FirstTangent.Seed2.proposal_binding, ``WholeBall.Seed2.direct_budget_passes, ``WholeBall.Seed2.direct_rate, ``WholeBall.Seed2.direct_radius, ``WholeBall.Seed2.direct_budget, ``ExactCenterGram.Seed2.DirectBox.rational_entry, ``HigherJets.strong_fourth_at_center, ``HigherJets.strong_fifth_on_interval] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas
