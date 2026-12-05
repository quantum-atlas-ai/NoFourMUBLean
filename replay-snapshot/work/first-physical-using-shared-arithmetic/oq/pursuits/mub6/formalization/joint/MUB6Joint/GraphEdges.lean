import NoFourMUBs.SeedAtlas.Cert
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0EdgeTransport
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportGraphLogic
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Util.CollectAxioms

/-! The original graph and physical non-edge conditions of the seed-zero Stage C certificate. -/

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.GraphEdges
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open QatlibOpenQuestions.MUB6 Seed0Support

noncomputable def phaseOf (a : Fin 741) (j : I6) : ℝ := StageCTerminal.phase (label a).center (finSumFinEquiv j)

noncomputable def vector (a : Fin 741) (x : I6 → ℝ) (i : Fin 6) : ℂ :=
  e (StageCTerminal.phase (label a).center i + x (finSumFinEquiv.symm i))

private theorem contained (a : Fin 741) (x : I6 → ℝ) (h : vnorm x ≤ (label a).radius) :
    (label a).contains (vector a x) := by
  let ix : I6 ≃ Fin 6 := finSumFinEquiv
  refine ⟨1,fun i => x (ix.symm i), norm_one, ?_, fun i => ?_⟩
  · rw [ix.symm.sum_comp (fun j => (x j)^2)]
    exact h
  · simp only [vector, e, TaoLinearEdge.phasor, one_mul, mul_comm Complex.I, ix]

private theorem inner (a b : Fin 741) (x y : I6 → ℝ) :
    (∑ i : Fin 6, star (vector a x i)*vector b y i) =
      star (Se' (phaseOf a) (phaseOf b) (fun j => x j-y j)) := by
  let ix : I6 ≃ Fin 6 := finSumFinEquiv
  rw [← ix.sum_comp (fun i => star (vector a x i)*vector b y i)]
  simpa only [ip, vector, phaseOf, ix, Equiv.symm_apply_apply, one_mul, star_one] using
    ip_label (phaseOf a) (phaseOf b) x y 1 1

/-- The physical non-edge proof on any checked row implies the release's two edge fields. -/
theorem physical {a b : Fin 741} (row : labelsPhysical a b) (P δ : RMat6) :
    ((orth a).testBit b.val = false → EdgeOExcl P δ (phaseOf a) (label a).radius (phaseOf b) (label b).radius) ∧
    ((cross a).testBit b.val = false → EdgeUExcl P δ (phaseOf a) (label a).radius (phaseOf b) (label b).radius) := by
  constructor
  · intro miss x y _ hx _ hy _ _ eq
    apply (row _ _ (contained a x hx) (contained b y hy)).1 miss
    rw [inner, eq, star_zero]
  · intro miss x y _ hx _ hy _ _ eq
    apply (row _ _ (contained a x hx) (contained b y hy)).2 miss
    rw [inner, Complex.normSq_eq_norm_sq, norm_star]
    exact eq

/-- The five-color obstruction supplies the precise graph predicate quantified by Stage C. -/
theorem no_cliques (C : Coloring) :
    NoTwoCliques (fun a b : Fin 741 => (orth a).testBit b.val = true)
      (fun a b : Fin 741 => (cross a).testBit b.val = true ∧ (cross b).testBit a.val = true) := by
  rintro ⟨A,B,_,_,oa,ob,ab⟩
  exact C.no_two_both (ι := I6) (by decide) ⟨A,B,oa,ob,ab⟩

#print axioms physical
#print axioms no_cliques
end MUB6Joint.GraphEdges
