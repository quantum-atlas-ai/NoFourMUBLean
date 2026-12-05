module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1620.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1620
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

private theorem window336 : PassesWindow (rowNatTest caps entries) 336 8 := by decide +kernel

private theorem window344 : PassesWindow (rowNatTest caps entries) 344 8 := by decide +kernel

private theorem window352 : PassesWindow (rowNatTest caps entries) 352 8 := by decide +kernel

private theorem window360 : PassesWindow (rowNatTest caps entries) 360 8 := by decide +kernel

private theorem window368 : PassesWindow (rowNatTest caps entries) 368 8 := by decide +kernel

private theorem window376 : PassesWindow (rowNatTest caps entries) 376 8 := by decide +kernel

theorem group256 : PassesWindow (rowNatTest caps entries) 256 128 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join (PassesWindow.join window256 window264) (PassesWindow.join window272 window280)) (PassesWindow.join (PassesWindow.join window288 window296) (PassesWindow.join window304 window312))) (PassesWindow.join (PassesWindow.join (PassesWindow.join window320 window328) (PassesWindow.join window336 window344)) (PassesWindow.join (PassesWindow.join window352 window360) (PassesWindow.join window368 window376))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1620
