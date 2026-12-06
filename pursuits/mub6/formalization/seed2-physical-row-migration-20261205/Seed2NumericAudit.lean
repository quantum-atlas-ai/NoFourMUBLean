module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoC1Numeric
import Lean.Elab.Command
import Lean.Util.CollectAxioms

run_cmd do
  for decl in [``QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed2.good_box, ``QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed2.enclosed_gram, ``QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed2.residual_test, ``QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed2.inverse_size, ``QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed2.inverse_residual, ``QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed2.forced_in_box, ``QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian.Seed2.short_ok, ``QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian.Seed2.angle_ok, ``QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian.Seed2.reference_ok, ``QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian.Seed2.left_ok] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
