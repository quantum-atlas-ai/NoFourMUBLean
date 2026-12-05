module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1583.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1583
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window256 : PassesWindow (rowNatTest caps entries) 256 8 := by decide +kernel

private theorem window264 : PassesWindow (rowNatTest caps entries) 264 8 := by decide +kernel

private theorem window272 : PassesWindow (rowNatTest caps entries) 272 8 := by decide +kernel

private theorem window280 : PassesWindow (rowNatTest caps entries) 280 8 := by decide +kernel

private theorem window288 : PassesWindow (rowNatTest caps entries) 288 8 := by decide +kernel

private theorem window296 : PassesWindow (rowNatTest caps entries) 296 8 := by decide +kernel

private theorem window304 : PassesWindow (rowNatTest caps entries) 304 8 := by decide +kernel

private theorem window312 : PassesWindow (rowNatTest caps entries) 312 8 := by decide +kernel

private theorem window320 : PassesWindow (rowNatTest caps entries) 320 8 := by decide +kernel

private theorem window328 : PassesWindow (rowNatTest caps entries) 328 8 := by decide +kernel

private theorem window336 : PassesWindow (rowNatTest caps entries) 336 3 := by decide +kernel

theorem group256 : PassesWindow (rowNatTest caps entries) 256 83 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join window256 window264) (PassesWindow.join window272 (PassesWindow.join window280 window288))) (PassesWindow.join (PassesWindow.join window296 (PassesWindow.join window304 window312)) (PassesWindow.join window320 (PassesWindow.join window328 window336))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1583
