module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1306.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1306
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window640 : PassesWindow (rowNatTest caps entries) 640 8 := by decide +kernel

private theorem window648 : PassesWindow (rowNatTest caps entries) 648 8 := by decide +kernel

private theorem window656 : PassesWindow (rowNatTest caps entries) 656 3 := by decide +kernel

theorem group640 : PassesWindow (rowNatTest caps entries) 640 19 :=
  (PassesWindow.join window640 (PassesWindow.join window648 window656))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1306
