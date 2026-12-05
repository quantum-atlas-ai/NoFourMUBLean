import MUB6Joint.PilotBox.Gauge
import MUB6Joint.Mixed.Group00PhysicalGerms
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Actual
open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center SideGram PublishedFlat.Physical CenterPhaseLift NormalGram
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (SeedMatrix)
open SourceEnclosure (sourceAngles)
open MUB6Joint.MixedFourier.PilotGerms

/-- A horizontal Frobenius bound implies every pointwise bound used by the frozen derivative. -/
theorem entry_error {q : Matrix S S ℝ} {stored : Matrix S S ℚ}
    (bound : Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored)) ≤ 1/2^18) (i j : S) :
    |NormalBasis.horizontal q i j-(stored i j:ℝ)| ≤ 1/131072 := by
  let M := NormalBasis.horizontal q-lift stored
  have a : (M i j)^2 ≤ ∑ k, (M i k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (M i k)) (Finset.mem_univ j)
  have b : (∑ k, (M i k)^2) ≤ sqMass M :=
    Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun k _ => sq_nonneg (M u k)) (Finset.mem_univ i)
  change |M i j| ≤ _
  calc |M i j| = Real.sqrt ((M i j)^2) := (Real.sqrt_sq_eq_abs _).symm
       _ ≤ Real.sqrt (sqMass M) := Real.sqrt_le_sqrt (a.trans b)
       _ ≤ 1/2^18 := bound
       _ ≤ 1/131072 := by norm_num

end MUB6Joint.PilotBox.Actual
