module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1398.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1398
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

private theorem window112 : PassesWindow (rowNatTest caps entries) 112 4 := by decide +kernel

theorem group0 : PassesWindow (rowNatTest caps entries) 0 116 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join window0 (PassesWindow.join window8 window16)) (PassesWindow.join (PassesWindow.join window24 window32) (PassesWindow.join window40 window48))) (PassesWindow.join (PassesWindow.join (PassesWindow.join window56 window64) (PassesWindow.join window72 window80)) (PassesWindow.join (PassesWindow.join window88 window96) (PassesWindow.join window104 window112))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1398
