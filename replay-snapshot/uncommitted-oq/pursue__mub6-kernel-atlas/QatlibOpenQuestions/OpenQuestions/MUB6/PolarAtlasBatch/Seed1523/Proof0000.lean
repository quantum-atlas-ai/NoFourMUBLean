module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1523.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1523
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window0 : PassesWindow (rowNatTest caps entries) 0 8 := by decide +kernel

private theorem window8 : PassesWindow (rowNatTest caps entries) 8 8 := by decide +kernel

private theorem window16 : PassesWindow (rowNatTest caps entries) 16 8 := by decide +kernel

private theorem window24 : PassesWindow (rowNatTest caps entries) 24 8 := by decide +kernel

private theorem window32 : PassesWindow (rowNatTest caps entries) 32 8 := by decide +kernel

private theorem window40 : PassesWindow (rowNatTest caps entries) 40 8 := by decide +kernel

private theorem window48 : PassesWindow (rowNatTest caps entries) 48 8 := by decide +kernel

private theorem window56 : PassesWindow (rowNatTest caps entries) 56 8 := by decide +kernel

private theorem window64 : PassesWindow (rowNatTest caps entries) 64 2 := by decide +kernel

theorem group0 : PassesWindow (rowNatTest caps entries) 0 66 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join window0 window8) (PassesWindow.join window16 window24)) (PassesWindow.join (PassesWindow.join window32 window40) (PassesWindow.join window48 (PassesWindow.join window56 window64))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1523
