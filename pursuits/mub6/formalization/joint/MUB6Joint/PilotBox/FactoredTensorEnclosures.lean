import MUB6Joint.PilotBox.ProjectionChannels
import MUB6Joint.PilotBox.TensorEnclosures
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.FactoredTensorEnclosures
open TangentArithmetic
open TensorEnclosures (Term)
open ProjectionChannels (rowMid rowWidth)

/-- Reindexing an unprojected midpoint only changes the named tensor column. -/
theorem rowMid_reindex {n : ℕ} (s : Tables) (term : Term n) (perm : Fin n → Fin n)
    (p : Fin 30) (j : Fin n) :
    rowMid s (term.reindex perm).products (term.reindex perm).sample p j =
      rowMid s term.products term.sample p (perm j) := rfl

/-- Reindexing an unprojected radius only changes the named tensor column. -/
theorem rowWidth_reindex {n : ℕ} (s : Tables) (term : Term n) (perm : Fin n → Fin n)
    (p : Fin 30) (j : Fin n) :
    rowWidth s (term.reindex perm).products (term.reindex perm).sample p j =
      rowWidth s term.products term.sample p (perm j) := rfl

/-- Sum the signed midpoint terms in the physical channels before applying the inverse. -/
theorem sum_midpoint {n m : ℕ} (s : Tables) (b : Inverse) (terms : Fin m → Term n)
    (factors : Fin m → ℤ) (i : Fin 21) (j : Fin n) :
    (∑ t, ProjectedTensorBox.midpoint s b (terms t).products (terms t).sample i j * factors t) =
      ∑ p, b i p * ∑ t, rowMid s (terms t).products (terms t).sample p j * factors t := by
  simp only [ProjectionChannels.midpoint, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Sum the outward radius terms before applying the absolute inverse coefficients. -/
theorem sum_width {n m : ℕ} (s : Tables) (b : Inverse) (terms : Fin m → Term n)
    (factors : Fin m → ℤ) (i : Fin 21) (j : Fin n) :
    (∑ t, ProjectedTensorBox.width s b (terms t).products (terms t).sample i j * factors t) =
      ∑ p, absInt (b i p) * ∑ t, rowWidth s (terms t).products (terms t).sample p j * factors t := by
  simp only [ProjectionChannels.width, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

#print axioms sum_midpoint
#print axioms sum_width
run_cmd do
  for decl in [``sum_midpoint, ``sum_width] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FactoredTensorEnclosures
