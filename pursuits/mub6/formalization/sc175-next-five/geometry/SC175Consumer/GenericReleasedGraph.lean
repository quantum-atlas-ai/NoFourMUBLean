import Mathlib.Logic.Equiv.Defs
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
/-- Transport the six-vertex clique obstruction to any equivalent vertex ordering. -/
theorem cast_of_source_graph {ι : Type} {n : Nat} (e : Fin 6 ≃ ι) (length : n = 408) (o u : Nat → Nat)
    (none : ¬ ∃ A B : Fin 6 → Fin 408,
      (∀ i j, i ≠ j → (o (A i)).testBit (A j) = true) ∧
      (∀ i j, i ≠ j → (o (B i)).testBit (B j) = true) ∧
      ∀ i j, (u (A i)).testBit (B j) = true) :
    ¬ ∃ A B : ι → Fin n, Function.Injective A ∧ Function.Injective B ∧
      (∀ i j, i ≠ j → (o (A i)).testBit (A j) = true) ∧
      (∀ i j, i ≠ j → (o (B i)).testBit (B j) = true) ∧
      ∀ i j, (u (A i)).testBit (B j) = true := by
  intro pair
  obtain ⟨A, B, _, _, orthA, orthB, crossAB⟩ := pair
  let vertex (j : Fin n) : Fin 408 := Fin.cast length j
  apply none
  refine ⟨fun i => vertex (A (e i)), fun i => vertex (B (e i)), ?_, ?_, ?_⟩
  · intro i j ne
    exact orthA (e i) (e j) (fun eqn => ne (e.injective eqn))
  · intro i j ne
    exact orthB (e i) (e j) (fun eqn => ne (e.injective eqn))
  · intro i j
    exact crossAB (e i) (e j)

#print axioms cast_of_source_graph
run_cmd do
  for ax in ← Lean.collectAxioms ``cast_of_source_graph do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
