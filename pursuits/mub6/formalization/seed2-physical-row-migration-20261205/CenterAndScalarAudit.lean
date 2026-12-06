module

import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Batch0002to0004
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoScalars
import Lean.Elab.Command
import Lean.Util.CollectAxioms

run_cmd do
  for decl in [``QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record0002.horizontal_oriented_root, ``QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record0002.vertical_oriented_root, ``QatlibOpenQuestions.MUB6.SeedAtlas.PhysicalCenter.Record0002.physical, ``QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record0003.horizontal_oriented_root, ``QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record0003.vertical_oriented_root, ``QatlibOpenQuestions.MUB6.SeedAtlas.PhysicalCenter.Record0003.physical, ``QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed2.source_passes] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
