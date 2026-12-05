module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2685.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2685
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window384 : PassesWindow (rowNatTest caps entries) 384 8 := by decide +kernel

private theorem window392 : PassesWindow (rowNatTest caps entries) 392 8 := by decide +kernel

private theorem window400 : PassesWindow (rowNatTest caps entries) 400 8 := by decide +kernel

private theorem window408 : PassesWindow (rowNatTest caps entries) 408 8 := by decide +kernel

private theorem window416 : PassesWindow (rowNatTest caps entries) 416 8 := by decide +kernel

private theorem window424 : PassesWindow (rowNatTest caps entries) 424 8 := by decide +kernel

theorem group384 : PassesWindow (rowNatTest caps entries) 384 48 :=
  (PassesWindow.join (PassesWindow.join window384 (PassesWindow.join window392 window400)) (PassesWindow.join window408 (PassesWindow.join window416 window424)))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2685
