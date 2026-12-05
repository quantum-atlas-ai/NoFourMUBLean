module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1566
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window896 : PassesWindow (rowNatTest caps entries) 896 8 := by decide +kernel

private theorem window904 : PassesWindow (rowNatTest caps entries) 904 8 := by decide +kernel

private theorem window912 : PassesWindow (rowNatTest caps entries) 912 8 := by decide +kernel

private theorem window920 : PassesWindow (rowNatTest caps entries) 920 8 := by decide +kernel

private theorem window928 : PassesWindow (rowNatTest caps entries) 928 8 := by decide +kernel

private theorem window936 : PassesWindow (rowNatTest caps entries) 936 8 := by decide +kernel

private theorem window944 : PassesWindow (rowNatTest caps entries) 944 8 := by decide +kernel

private theorem window952 : PassesWindow (rowNatTest caps entries) 952 8 := by decide +kernel

private theorem window960 : PassesWindow (rowNatTest caps entries) 960 8 := by decide +kernel

private theorem window968 : PassesWindow (rowNatTest caps entries) 968 8 := by decide +kernel

private theorem window976 : PassesWindow (rowNatTest caps entries) 976 8 := by decide +kernel

private theorem window984 : PassesWindow (rowNatTest caps entries) 984 8 := by decide +kernel

private theorem window992 : PassesWindow (rowNatTest caps entries) 992 8 := by decide +kernel

private theorem window1000 : PassesWindow (rowNatTest caps entries) 1000 8 := by decide +kernel

private theorem window1008 : PassesWindow (rowNatTest caps entries) 1008 8 := by decide +kernel

private theorem window1016 : PassesWindow (rowNatTest caps entries) 1016 8 := by decide +kernel

theorem group896 : PassesWindow (rowNatTest caps entries) 896 128 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join (PassesWindow.join window896 window904) (PassesWindow.join window912 window920)) (PassesWindow.join (PassesWindow.join window928 window936) (PassesWindow.join window944 window952))) (PassesWindow.join (PassesWindow.join (PassesWindow.join window960 window968) (PassesWindow.join window976 window984)) (PassesWindow.join (PassesWindow.join window992 window1000) (PassesWindow.join window1008 window1016))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1566
