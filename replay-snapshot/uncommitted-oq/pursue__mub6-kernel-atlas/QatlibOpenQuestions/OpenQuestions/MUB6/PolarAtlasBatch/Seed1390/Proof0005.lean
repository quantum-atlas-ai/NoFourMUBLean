module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1390.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1390
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window640 : PassesWindow (rowNatTest caps entries) 640 8 := by decide +kernel

private theorem window648 : PassesWindow (rowNatTest caps entries) 648 8 := by decide +kernel

private theorem window656 : PassesWindow (rowNatTest caps entries) 656 8 := by decide +kernel

private theorem window664 : PassesWindow (rowNatTest caps entries) 664 2 := by decide +kernel

theorem group640 : PassesWindow (rowNatTest caps entries) 640 26 :=
  (PassesWindow.join (PassesWindow.join window640 window648) (PassesWindow.join window656 window664))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1390
