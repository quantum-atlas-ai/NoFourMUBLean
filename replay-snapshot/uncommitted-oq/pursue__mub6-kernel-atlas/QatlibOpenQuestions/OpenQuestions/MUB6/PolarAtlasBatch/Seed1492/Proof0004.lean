module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1492.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1492
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window512 : PassesWindow (rowNatTest caps entries) 512 8 := by decide +kernel

private theorem window520 : PassesWindow (rowNatTest caps entries) 520 8 := by decide +kernel

private theorem window528 : PassesWindow (rowNatTest caps entries) 528 8 := by decide +kernel

theorem group512 : PassesWindow (rowNatTest caps entries) 512 24 :=
  (PassesWindow.join window512 (PassesWindow.join window520 window528))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1492
