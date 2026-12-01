module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasWholeBallScalarData

/-!
# Conservative full-radius predictor scalars for the first original source record
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed0

/-- Retain the released radius and phase budget while using the new analytic upper bounds. -/
def calibrated : Bounds := {source with
  tau := 3/1250, u := 1000251/1000000, x := 1+1/10^10, beta := 1319/1000,
  c := 3, d := 6, l3 := 8, a2 := 16, l3a := 55, t3 := 9/2, t4 := 110, l5 := 500,
  gapP := 1/7500, gapU := 1/4000}

/-- The original finite numerical scalar tests hold strictly on the full released radius. -/
theorem calibrated_passes : calibrated.passes=true := by decide +kernel

theorem calibrated_margins : calibrated.rate<406/1000 ∧
    17/100000 < calibrated.tau-(calibrated.residual+calibrated.rate*calibrated.tau) ∧
    calibrated.error<9154/1000000 ∧ 49/100000<calibrated.budget-calibrated.error := by decide +kernel

end QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall.Seed0
