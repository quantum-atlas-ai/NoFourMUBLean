module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1591.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1591
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window128 : PassesWindow (rowNatTest caps entries) 128 8 := by decide +kernel

private theorem window136 : PassesWindow (rowNatTest caps entries) 136 8 := by decide +kernel

private theorem window144 : PassesWindow (rowNatTest caps entries) 144 8 := by decide +kernel

private theorem window152 : PassesWindow (rowNatTest caps entries) 152 8 := by decide +kernel

private theorem window160 : PassesWindow (rowNatTest caps entries) 160 8 := by decide +kernel

private theorem window168 : PassesWindow (rowNatTest caps entries) 168 8 := by decide +kernel

private theorem window176 : PassesWindow (rowNatTest caps entries) 176 8 := by decide +kernel

private theorem window184 : PassesWindow (rowNatTest caps entries) 184 8 := by decide +kernel

private theorem window192 : PassesWindow (rowNatTest caps entries) 192 8 := by decide +kernel

private theorem window200 : PassesWindow (rowNatTest caps entries) 200 8 := by decide +kernel

private theorem window208 : PassesWindow (rowNatTest caps entries) 208 8 := by decide +kernel

private theorem window216 : PassesWindow (rowNatTest caps entries) 216 8 := by decide +kernel

private theorem window224 : PassesWindow (rowNatTest caps entries) 224 8 := by decide +kernel

private theorem window232 : PassesWindow (rowNatTest caps entries) 232 8 := by decide +kernel

private theorem window240 : PassesWindow (rowNatTest caps entries) 240 8 := by decide +kernel

private theorem window248 : PassesWindow (rowNatTest caps entries) 248 8 := by decide +kernel

theorem group128 : PassesWindow (rowNatTest caps entries) 128 128 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join (PassesWindow.join window128 window136) (PassesWindow.join window144 window152)) (PassesWindow.join (PassesWindow.join window160 window168) (PassesWindow.join window176 window184))) (PassesWindow.join (PassesWindow.join (PassesWindow.join window192 window200) (PassesWindow.join window208 window216)) (PassesWindow.join (PassesWindow.join window224 window232) (PassesWindow.join window240 window248))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1591
