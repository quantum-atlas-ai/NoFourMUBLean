import MUB6Joint.PilotBox.ProjectedTensorBox
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.ProjectionChannels
open TangentArithmetic
open ProjectedTensorBox (Products)

/-- The midpoint in a single physical Gram channel, before the left projection. -/
def rowMid {n : ℕ} (s : Tables) (m : Products n) (sample : Fin 30 → Fin 30)
    (p : Fin 30) (j : Fin n) : ℤ :=
  ∑ k, m p k j * coefficient s (sample p) k

/-- The outward error in a physical Gram channel, before the left projection. -/
def rowWidth {n : ℕ} (s : Tables) (m : Products n) (sample : Fin 30 → Fin 30)
    (p : Fin 30) (j : Fin n) : ℤ :=
  ∑ k, absInt (m p k j) * TangentArithmetic.width s (sample p) k

/-- The projected midpoint is the left projection of the separately computed channels. -/
theorem midpoint {n : ℕ} (s : Tables) (b : Inverse) (m : Products n)
    (sample : Fin 30 → Fin 30) (i : Fin 21) (j : Fin n) :
    ProjectedTensorBox.midpoint s b m sample i j = ∑ p, b i p * rowMid s m sample p j := by
  simp only [ProjectedTensorBox.midpoint, rowMid, Finset.mul_sum, mul_assoc]

private theorem absInt_mul (a b : ℤ) : absInt (a*b) = absInt a * absInt b := by
  simp [absInt, Int.natAbs_mul]

/-- The original outward radius is the absolute left projection of the channel radii. -/
theorem width {n : ℕ} (s : Tables) (b : Inverse) (m : Products n)
    (sample : Fin 30 → Fin 30) (i : Fin 21) (j : Fin n) :
    ProjectedTensorBox.width s b m sample i j = ∑ p, absInt (b i p) * rowWidth s m sample p j := by
  simp only [ProjectedTensorBox.width, rowWidth, Finset.mul_sum, absInt_mul, mul_assoc]

#print axioms midpoint
#print axioms width
run_cmd do
  for decl in [``midpoint, ``width] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.ProjectionChannels
