import MUB6Joint.HintCover
import MUB6Joint.HintBinding
import MUB6Joint.GraphEdges
import MUB6Joint.FirstTerminal
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IntegerEdges
import Lean.Util.CollectAxioms

/-! The original first seed ball from finite sub-slab and physical edge checks. -/
set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.HintedBall
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check
open QatlibOpenQuestions.MUB6 Seed0Support

private noncomputable abbrev P := (1/(2*Real.pi)) • Pmat tab.pq
private noncomputable abbrev T := Tmat tcfg2 tq2

private theorem reversed (u v x y : I6 → ℝ) :
    Se' v u (fun j => y j-x j) = star (Se' u v (fun j => x j-y j)) := by
  simp only [Se',Qe,star_sum,star_mul',star_e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e_add, ← e_add]
  congr 1
  ring

private theorem false_bit {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

private theorem cross_missing (rows : RowRange 0 741) (a b : Fin 741)
    (missing : ¬ ((cross a).testBit b.val = true ∧ (cross b).testBit a.val = true)) (δ : RMat6) :
    EdgeUExcl P δ (GraphEdges.phaseOf a) (label a).radius (GraphEdges.phaseOf b) (label b).radius := by
  by_cases forward : (cross a).testBit b.val = true
  · have absent := false_bit (fun h => missing ⟨forward,h⟩)
    have rev := (GraphEdges.physical (labels_of_complete_range rows b a) P δ).2 absent
    intro x y hx bx hy by' cx cy eq
    apply rev y x hy by' hx bx cy cx
    rw [reversed, norm_star]
    exact eq
  · exact (GraphEdges.physical (labels_of_complete_range rows a b) P δ).2 (false_bit forward)

/-- The complete, finite outstanding leaf and graph checks package into the release's genuine StageCCert. -/
noncomputable def stage (checks : HintCover.Checks) (rows : RowRange 0 741) (color : Coloring) :
    HintBinding.CheckedStage where
  ι := {p : (I6 → ℝ) × ℝ // p.1 j0 = 0 ∧ 0 ≤ p.2 ∧
    ((∀ δ, Admissible T tq2.rHbar tq2.nbar pq.rbar pq.rFbar δ → LeafRej P δ p.1 p.2) ∨
      HintOwners.Labelled p.1 p.2)}
  α := Fin 741
  u l := l.1.1
  a l := l.1.2
  v := GraphEdges.phaseOf
  s b := (label b).radius
  O a b := (orth a).testBit b.val = true
  U a b := (cross a).testBit b.val = true ∧ (cross b).testBit a.val = true
  hu0 l := l.2.1
  htree β h0 cube := by
    obtain ⟨u,a,hu,ha,dist,which⟩ := HintCover.closed checks β h0 cube
    exact ⟨⟨(u,a),hu,ha,which⟩,ha,dist⟩
  hleaf l := l.2.2.2
  hsmall := FirstTerminal.small
  hO a b h δ _ := (GraphEdges.physical (labels_of_complete_range rows a b) P δ).1 (false_bit h)
  hU a b h δ _ := cross_missing rows a b h δ
  hgraph := GraphEdges.no_cliques color

/-- The actual published seed-zero matrix, frame, C1 and Stage C on the same input. -/
noncomputable def original (checks : HintCover.Checks) (rows : RowRange 0 741) (color : Coloring) :
    NoFourMUBs.SeedAtlas.SeedBallCert := HintBinding.ball (stage checks rows color)

#print axioms original
run_cmd do
  for ax in ← Lean.collectAxioms ``original do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.HintedBall
