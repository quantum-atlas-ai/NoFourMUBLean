import MUB6Joint.TaoExclusion
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint
open NoFourMUBs Hadamard6

/-- Read back the physical Tao exclusion at the exact new dependency lock. -/
theorem tao_excludes_at_lock : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H :=
  tao_excludes

#print axioms tao_excludes_at_lock
run_cmd do
  for ax in ← Lean.collectAxioms ``tao_excludes_at_lock do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint
