import MUB6Joint.FourierPilot.Seed2346
import MUB6Joint.FourierTableChecks
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 80000
set_option maxHeartbeats 0
namespace MUB6Joint.FourierPilot.Seed2346Checks
open QatlibOpenQuestions.MUB6.SeedAtlas
open Laurent SourceFourier StrictEndpoints MUB6Joint.FourierPhaseGrid MUB6Joint.FourierTableChecks Seed2346
def amplitude (j : Index) : Pair := decode characters[j.val]! 50
def radial (j : Index) : ℚ := (diameters[j.val]!:ℚ)/2^40

theorem small (j : Fin 4) : |angles j| ≤ 4 := by fin_cases j <;> decide +kernel
theorem initial_character (j : Index) : amplitude j = rounded angles (frequency j) := by
  have h : ∀ i : Index, amplitude i = rounded angles (frequency i) := by
    simp only [rounded, product, base, initial_ok]
    decide +kernel
  exact h j
theorem radial_nonneg (j : Index) : 0 ≤ radial j := by unfold radial; positivity
theorem diam : ∀ i : Index, ∑ j, (dir scaled (frequency i) j)^2 ≤ (radial i)^2 := by decide +kernel
theorem center : (∑ i : Index, (coefficient i:ℚ)*(amplitude i).1) = ((atSeed 2346).center:ℚ)/2^50 := by decide +kernel
theorem tail_bound : ∑ i : Index, |(coefficient i:ℚ)| *(radial i)^5 ≤ ((atSeed 2346).tail:ℚ)/(2^40)^5 := by decide +kernel
#print axioms initial_character
run_cmd do
  for ax in ← Lean.collectAxioms ``initial_character do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FourierPilot.Seed2346Checks
