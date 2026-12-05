module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1540.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1540
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window256 : PassesWindow (rowNatTest caps entries) 256 8 := by decide +kernel

private theorem window264 : PassesWindow (rowNatTest caps entries) 264 8 := by decide +kernel

private theorem window272 : PassesWindow (rowNatTest caps entries) 272 8 := by decide +kernel

private theorem window280 : PassesWindow (rowNatTest caps entries) 280 8 := by decide +kernel

private theorem window288 : PassesWindow (rowNatTest caps entries) 288 3 := by decide +kernel

theorem group256 : PassesWindow (rowNatTest caps entries) 256 35 :=
  (PassesWindow.join (PassesWindow.join window256 window264) (PassesWindow.join window272 (PassesWindow.join window280 window288)))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1540
