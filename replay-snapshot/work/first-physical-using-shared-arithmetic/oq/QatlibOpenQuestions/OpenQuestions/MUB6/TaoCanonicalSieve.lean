module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoTerminalBox
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoTerminalSourceLookup
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoUnbiasedTerminal
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLabelledBasis
import Lean.Util.CollectAxioms

/-!
# The four finite Tao refinements suffice to exclude an unbiased orthogonal basis
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoRefined

open TaoLinearEdge TaoTerminal TaoStageCTerminal

/-- Any physical vector over an actual M=96 survivor lies in a published label,
including its arbitrary global phase. The two encodings use opposite digit orders. -/
theorem label_of_terminal (w : Fin 6 → ℂ) (hg : ‖w 0‖ = 1) (j : Fin 6270) (u : Fin 5 → ℝ)
    (cell : InBox 96 (component 96 (level96.keptCode j.val)) u)
    (coords : ∀ i : Fin 5, w i.succ = w 0 * phasor (u i)) :
    ∃ l : Fin 155, InPublishedLabel l w := by
  obtain ⟨c,hc,b,hb,digits⟩ := Published.source_member j
  exact ⟨c.index, TaoTerminalBox.vector_of_matching_digits c (List.all_eq_true.mp Published.all_clusters _ hc)
    (List.all_eq_true.mp Published.all_centres _ hc) b hb _ digits w hg u cell coords⟩

/-- The physical Tao obstruction depends only on the finite classifications of
original indices at M=12, 24, 48, 96. The M=6 level and closed-box geometry are proved. -/
theorem no_unbiased_basis_of_classifications (h12 : PhysicalTwelve) (h24 : PhysicalClassification level24)
    (h48 : PhysicalClassification level48) (h96 : PhysicalClassification level96)
    (w : Fin 6 → Fin 6 → ℂ) (flat : ∀ i k, ‖w i k‖ = 1) (ub : ∀ i, ColumnUnbiased (w i)) :
    ¬ ∀ i j, i ≠ j → ∑ t, star (w i t)*w j t = 0 := by
  apply no_six_from_published_labels w
  intro i
  obtain ⟨j,u,mem,coords⟩ := vector_to_terminal h12 h24 h48 h96 (w i) (flat i) (ub i)
  exact label_of_terminal (w i) (flat i 0) j u mem coords

#print axioms no_unbiased_basis_of_classifications
run_cmd do
  for a in ← Lean.collectAxioms ``no_unbiased_basis_of_classifications do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end QatlibOpenQuestions.MUB6.TaoRefined
