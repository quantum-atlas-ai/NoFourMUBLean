import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003SourceData
import MUB6Joint.Seed3SharpScalarBudget
import MUB6Joint.Seed3SharpScalarRevised
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.Seed3SharpGraph
open QatlibOpenQuestions.MUB6.SeedAtlas
open WholeBall

/-- Keep the released seed's actual radius, normal tube and accepted phase
budget. The more conservative stored-frame gaps already proved on the same
source chart are allowed; the sharp derivative bounds are instantiated later. -/
def sharpBudget : Bounds := { WholeBall.Seed3.source with
  u := 1000000001/1000000000, x := 1000000001/1000000000,
  beta := 348607/250000, c := 34251/20000, d := 31177/10000,
  l3 := 837971/125000, a2 := 521/250, l3a := 1179/25,
  t3 := 199663/62500, t4 := 4468211/1000000, l5 := 53809/500,
  gapP := 1/7500, gapU := 1/4000 }

theorem original_r : sharpBudget.r=SourceData.Seed3.radius := by decide +kernel
theorem original_tau : sharpBudget.tau=WholeBall.Seed3.source.tau := rfl
theorem original_n : sharpBudget.budget=SourceData.Seed3.budget := by decide +kernel
theorem original_r_numeric : sharpBudget.r=(3602879701896397/36028797018963968:ℚ) := rfl
theorem original_tau_numeric : sharpBudget.tau=(3199121894032037/4611686018427387904:ℚ) := rfl
theorem sharp_passes : sharpBudget.passes=true := by decide +kernel
theorem sharp_rate : sharpBudget.rate=MUB6Joint.Seed3SharpScalar.rate := by decide +kernel
theorem sharp_residual : sharpBudget.residual=MUB6Joint.Seed3SharpScalar.b0PhysicalBudget := by decide +kernel
theorem sharp_base : sharpBudget.base=MUB6Joint.Seed3SharpScalar.base := by decide +kernel
theorem frame_le : (NormalBasis.frameBound:ℝ)≤(sharpBudget.x:ℝ) := by
  exact (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel)

#print axioms sharp_passes
run_cmd do
  for n in [``original_r,``original_tau,``original_n,``sharp_passes,``sharp_rate,``sharp_residual,``sharp_base,``frame_le] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed3SharpGraph
