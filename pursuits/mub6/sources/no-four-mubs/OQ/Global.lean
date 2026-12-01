import NoFourMUBs.OQ.Model
import NoFourMUBs.SeedAtlas.EdgeXFinal
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! A strict consumer of the published global theorem and its certificate input. -/

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix

namespace NoFourMUBs.OQ

/-- A complete seed atlas excludes arbitrary four-basis witnesses. -/
theorem noFourMatrixBases (C : SeedAtlas.EdgeX.EdgeAtlasCertificate) : ¬ FourMatrixBases :=
  fun witness => EdgeXFinal.no_four_mubs_seed C (fourMUBs_iff_fourMatrixBases.mpr witness)

example (C : SeedAtlas.EdgeX.EdgeAtlasCertificate) :
    ¬ ∃ U : Fin 4 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ,
      (∀ k, U k * (U k)ᴴ = 1 ∧ (U k)ᴴ * U k = 1) ∧
      ∀ k l, k ≠ l → ∀ i j, Complex.normSq (((U k)ᴴ * U l) i j) = 1 / 6 :=
  noFourMatrixBases C

#print axioms EdgeXFinal.no_four_mubs_seed
#print axioms noFourMatrixBases

open Lean in
run_cmd do
  for target in #[``EdgeXFinal.no_four_mubs_seed, ``noFourMatrixBases] do
    for axiomName in ← collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"

end NoFourMUBs.OQ
