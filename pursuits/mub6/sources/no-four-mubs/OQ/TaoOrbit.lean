import NoFourMUBs.OQ.TaoLabel
import NoFourMUBs.StageC.Assembly
import NoFourMUBs.Invariance
import Hadamard6.TaoAtlas
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoOrthogonalityGraph
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Connect the 155 published Tao labels to the physical fourth-basis obstruction. -/

set_option autoImplicit false
set_option warningAsError true

open Hadamard6 NoFourMUBs.StageC Qatlib.MUB.TaoGraph

namespace NoFourMUBs.OQ

/-- Exponent array used by the published Arb interval checker. -/
def taoExponent : Matrix (Fin 6) (Fin 6) ℕ :=
  !![0, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 2, 2;
     0, 1, 0, 2, 2, 1;
     0, 1, 2, 0, 1, 2;
     0, 2, 2, 1, 0, 1;
     0, 2, 1, 2, 1, 0]

/-- The checker and the physical model use the same column and row ordering. -/
theorem taoMatrix_eq_published_phase (ω : ℂ) (i j : I6) :
    taoMatrix ω i j = ω ^ taoExponent (finSumFinEquiv i) (finSumFinEquiv j) := by
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;> simp [taoMatrix, taoExponent, finSumFinEquiv]

/-- Centre phases in cycles. The dephased first entry is zero. -/
noncomputable def taoCentre (l : Fin 155) (i : I6) : ℝ :=
  Fin.cases 0 (fun k : Fin 5 => ((2 * (centreBins.get l).get k + 1 : ℕ) : ℝ) / 192)
    ((finSumFinEquiv : I6 ≃ Fin 6) i)

/-- For the standard Tao matrix, candidate coverage and orthogonality tests on distinct
labels suffice. The same-label case follows from the certified radius. -/
theorem not_quartetEdge_standardTao_of_labels
    (hcover : ∀ w, Flat w → ColUnb (taoMatrix standardOmega) w →
      ∃ a, InLabel (taoCentre a) (actualLabelRadius a) w)
    (hedges : ∀ a b, a ≠ b → ∀ w w', Flat w → Flat w' →
      ColUnb (taoMatrix standardOmega) w → ColUnb (taoMatrix standardOmega) w' →
      InLabel (taoCentre a) (actualLabelRadius a) w →
      InLabel (taoCentre b) (actualLabelRadius b) w' → ip w w' = 0 → Adjacent a b) :
    ¬ QuartetEdge (taoMatrix standardOmega) := by
  rintro ⟨K, _, hK, _, h1K, _, hTK, _, _⟩
  have flat (i : I6) := flat_scol h1K i
  have unb (i : I6) := colUnb_scol hTK i
  choose label member using fun i => hcover (scol K i) (flat i) (unb i)
  let e : I6 ≃ Fin 6 := finSumFinEquiv
  apply no_six_clique
  refine ⟨fun i => label (e.symm i), ?_⟩
  intro i j hij
  have orth := orth_scol hK (e.symm.injective.ne hij)
  by_cases same : label (e.symm i) = label (e.symm j)
  · have member' := member (e.symm j)
    rw [← same] at member'
    exact False.elim (tao_same_label_not_orthogonal _ (member _) member' orth)
  · exact hedges _ _ same _ _ (flat _) (flat _) (unb _) (unb _) (member _) (member _) orth

/-- Conjugating the displayed Tao matrix conjugates its cubic parameter. -/
theorem conjugate_taoMatrix (ω : ℂ) :
    conjM (taoMatrix ω) = taoMatrix ((starRingEnd ℂ) ω) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;> simp [conjM, taoMatrix]

/-- Excluding the standard representative excludes every matrix in either Tao orbit. -/
theorem taoExcluded_of_standard (hstandard : ¬ QuartetEdge (taoMatrix standardOmega)) :
    ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H := by
  rintro H _ ⟨ω, hω, hEq⟩ hQ
  have hT := quartetEdge_of_equivalent hEq hQ
  rcases cubicRoot_eq_one_or_primitive_or_sq standardOmega_isPrimitiveCubicPhase
      (primitiveCubicPhase_cube hω) with hone | hstandard' | hsquare
  · exact primitiveCubicPhase_ne_one hω hone
  · exact hstandard (hstandard' ▸ hT)
  · have hωconj : ω = (starRingEnd ℂ) standardOmega :=
      hsquare.trans (primitiveCubicPhase_star standardOmega_isPrimitiveCubicPhase).symm
    have hc := quartetEdge_conjM hT
    rw [conjugate_taoMatrix, hωconj] at hc
    exact hstandard (by simpa using hc)

#print axioms not_quartetEdge_standardTao_of_labels
#print axioms taoExcluded_of_standard

open Lean in
run_cmd do
  for target in #[``not_quartetEdge_standardTao_of_labels, ``taoExcluded_of_standard] do
    for axiomName in ← collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"

end NoFourMUBs.OQ
