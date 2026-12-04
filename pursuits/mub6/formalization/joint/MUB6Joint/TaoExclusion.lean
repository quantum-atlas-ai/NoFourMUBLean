import MUB6Joint.TaoColumns
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoCanonicalSieve
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12FullPhysical
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.All24
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.All48
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.All96
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint
open NoFourMUBs Hadamard6
open QatlibOpenQuestions.MUB6 TaoRefined

/-- Every Hadamard matrix in the Tao orbit fails to extend to a quartet. -/
theorem tao_excludes : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H :=
  TaoColumns.orbit (no_unbiased_basis_of_classifications TaoM12.all_originals_physical
    All24.physical All48.physical All96.physical)

#print axioms tao_excludes
run_cmd do
  for ax in ← Lean.collectAxioms ``tao_excludes do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "tao_excludes uses {ax}"
end MUB6Joint
