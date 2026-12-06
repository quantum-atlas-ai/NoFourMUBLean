module

import QatlibOpenQuestions.OpenQuestions.MUB6.T0Shard1145to1147
import Lean.Util.CollectAxioms

run_cmd do
  for decl in [``QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard1145to1147.all_entries, ``QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard1145to1147.all_valid, ``QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard1145to1147.keys_eq, ``QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard1145to1147.row1145cap0_valid, ``QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard1145to1147.row1145cap6_valid, ``QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer.Shard1145to1147.row1146cap3_valid] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
