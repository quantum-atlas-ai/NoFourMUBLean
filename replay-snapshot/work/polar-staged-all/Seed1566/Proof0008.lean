module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1566
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window1024 : PassesWindow (rowNatTest caps entries) 1024 8 := by decide +kernel

private theorem window1032 : PassesWindow (rowNatTest caps entries) 1032 8 := by decide +kernel

private theorem window1040 : PassesWindow (rowNatTest caps entries) 1040 8 := by decide +kernel

private theorem window1048 : PassesWindow (rowNatTest caps entries) 1048 8 := by decide +kernel

private theorem window1056 : PassesWindow (rowNatTest caps entries) 1056 8 := by decide +kernel

private theorem window1064 : PassesWindow (rowNatTest caps entries) 1064 8 := by decide +kernel

private theorem window1072 : PassesWindow (rowNatTest caps entries) 1072 8 := by decide +kernel

private theorem window1080 : PassesWindow (rowNatTest caps entries) 1080 8 := by decide +kernel

private theorem window1088 : PassesWindow (rowNatTest caps entries) 1088 8 := by decide +kernel

private theorem window1096 : PassesWindow (rowNatTest caps entries) 1096 8 := by decide +kernel

private theorem window1104 : PassesWindow (rowNatTest caps entries) 1104 8 := by decide +kernel

private theorem window1112 : PassesWindow (rowNatTest caps entries) 1112 8 := by decide +kernel

private theorem window1120 : PassesWindow (rowNatTest caps entries) 1120 8 := by decide +kernel

theorem group1024 : PassesWindow (rowNatTest caps entries) 1024 104 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join window1024 (PassesWindow.join window1032 window1040)) (PassesWindow.join window1048 (PassesWindow.join window1056 window1064))) (PassesWindow.join (PassesWindow.join window1072 (PassesWindow.join window1080 window1088)) (PassesWindow.join (PassesWindow.join window1096 window1104) (PassesWindow.join window1112 window1120))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1566
