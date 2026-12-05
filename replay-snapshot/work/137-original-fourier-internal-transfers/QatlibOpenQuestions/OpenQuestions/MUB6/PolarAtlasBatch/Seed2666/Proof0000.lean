module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2666.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2666
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window0 : PassesWindow (rowNatTest caps entries) 0 8 := by decide +kernel

private theorem window8 : PassesWindow (rowNatTest caps entries) 8 8 := by decide +kernel

private theorem window16 : PassesWindow (rowNatTest caps entries) 16 8 := by decide +kernel

private theorem window24 : PassesWindow (rowNatTest caps entries) 24 8 := by decide +kernel

private theorem window32 : PassesWindow (rowNatTest caps entries) 32 8 := by decide +kernel

private theorem window40 : PassesWindow (rowNatTest caps entries) 40 8 := by decide +kernel

private theorem window48 : PassesWindow (rowNatTest caps entries) 48 8 := by decide +kernel

private theorem window56 : PassesWindow (rowNatTest caps entries) 56 8 := by decide +kernel

private theorem window64 : PassesWindow (rowNatTest caps entries) 64 8 := by decide +kernel

private theorem window72 : PassesWindow (rowNatTest caps entries) 72 8 := by decide +kernel

private theorem window80 : PassesWindow (rowNatTest caps entries) 80 8 := by decide +kernel

private theorem window88 : PassesWindow (rowNatTest caps entries) 88 8 := by decide +kernel

private theorem window96 : PassesWindow (rowNatTest caps entries) 96 8 := by decide +kernel

private theorem window104 : PassesWindow (rowNatTest caps entries) 104 8 := by decide +kernel

private theorem window112 : PassesWindow (rowNatTest caps entries) 112 8 := by decide +kernel

private theorem window120 : PassesWindow (rowNatTest caps entries) 120 8 := by decide +kernel

theorem group0 : PassesWindow (rowNatTest caps entries) 0 128 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join (PassesWindow.join window0 window8) (PassesWindow.join window16 window24)) (PassesWindow.join (PassesWindow.join window32 window40) (PassesWindow.join window48 window56))) (PassesWindow.join (PassesWindow.join (PassesWindow.join window64 window72) (PassesWindow.join window80 window88)) (PassesWindow.join (PassesWindow.join window96 window104) (PassesWindow.join window112 window120))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2666
