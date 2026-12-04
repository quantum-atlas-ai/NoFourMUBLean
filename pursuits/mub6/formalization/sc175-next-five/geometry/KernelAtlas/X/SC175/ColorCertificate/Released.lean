import KernelAtlas.X.SC175.ColorCertificate.Six
import KernelAtlas.SC175Replay.LabelSizes
import SC175Consumer.GenericReleasedGraph
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate

/-- Apply the checked six-vertex obstruction at the original label cardinality. -/
theorem noTwoReleased : ¬ ∃ A B : Fin 3 ⊕ Fin 3 → Fin labs2.length,
    Function.Injective A ∧ Function.Injective B ∧
    (∀ i j, i ≠ j → (oR2 (A i)).testBit (A j) = true) ∧
    (∀ i j, i ≠ j → (oR2 (B i)).testBit (B j) = true) ∧
    ∀ i j, (uR2 (A i)).testBit (B j) = true :=
  cast_of_source_graph (ι := Fin 3 ⊕ Fin 3) (n := labs2.length)
    (finSumFinEquiv (m := 3) (n := 3)).symm
    ReplayLabelSizes.count oR2 uR2 no_two_six

#print axioms noTwoReleased
run_cmd do
  for ax in ← Lean.collectAxioms ``noTwoReleased do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
