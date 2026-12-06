import MUB6Joint.Seed3SharpScalarBudget
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.Seed3SharpScalar

/-- A slightly larger fourth coefficient accommodates the physical source's
verified reference-error budget. The original parameter and normal radii are
unchanged, and the sharply integrated contraction rate is unchanged. -/
def t4PhysicalBudget : ℚ := 4468211/1000000
def b0PhysicalBudget : ℚ := t3*r^3/6+t4PhysicalBudget*r^4/24+L5*r^5/120
theorem revised_strict : 0<tau ∧ 0≤rate ∧ rate<1 ∧ b0PhysicalBudget+rate*tau<tau := by
  decide +kernel
#print axioms revised_strict
run_cmd do
  for ax in ← Lean.collectAxioms ``revised_strict do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed3SharpScalar
