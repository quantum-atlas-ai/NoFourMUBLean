module

public import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasMaximum
public import QatlibOpenQuestions.OpenQuestions.MUB6.BasisColumnsBridge

/-!
# The exact maximum stated on complete complex orthonormal bases
oq_supports: mub6
-/

public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibDev.OpenQuestions.MUB6

/-- A four-matrix exclusion is necessary and sufficient for three to be the
greatest number of complete mutually unbiased orthonormal bases in dimension six. -/
theorem greatest_complete_iff_no_atlas_quartet :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 ↔
      ¬ AdmitsMatrixFamily (Fin 3 ⊕ Fin 3) 4 := by
  have heq : attainableBasisCounts = {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} := by
    ext k
    exact mub_family_exists_iff_complete_bases k
  rw [← heq]
  exact greatest_three_iff_no_atlas_quartet

end QatlibDev.OpenQuestions.MUB6
