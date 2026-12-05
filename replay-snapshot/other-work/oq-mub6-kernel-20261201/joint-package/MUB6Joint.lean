import NoFourMUBs.OQ.Global
import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasMaximum
import QatlibOpenQuestions.OpenQuestions.MUB6.BasisColumnsBridge
import Lean.Util.CollectAxioms

/-! The actual producer and consumer on a single Lean 4.35 / Mathlib lock. -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.Joint

open QatlibDev.OpenQuestions.MUB6

/-- The two packages have definitionally equal unrestricted four-matrix inputs. -/
theorem same_four_bases :
    AdmitsMatrixFamily (Fin 3 ⊕ Fin 3) 4 ↔ NoFourMUBs.OQ.FourMatrixBases := Iff.rfl

/-- A concrete atlas certificate would now give exactly the maximum for actual bases. -/
theorem greatest_three_of_atlas (C : NoFourMUBs.SeedAtlas.EdgeX.EdgeAtlasCertificate) :
    IsGreatest attainableBasisCounts 3 :=
  greatest_three_iff_no_atlas_quartet.mpr
    (fun h => NoFourMUBs.OQ.noFourMatrixBases C (same_four_bases.mp h))

/-- The same greatest element expressed directly on complex orthonormal bases. -/
theorem greatest_three_complete_of_atlas (C : NoFourMUBs.SeedAtlas.EdgeX.EdgeAtlasCertificate) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  have heq : attainableBasisCounts = {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} := by
    ext k
    exact mub_family_exists_iff_complete_bases k
  rw [← heq]
  exact greatest_three_of_atlas C

run_cmd
  for n in #[``greatest_three_of_atlas, ``greatest_three_complete_of_atlas] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end QatlibOpenQuestions.MUB6.Joint
