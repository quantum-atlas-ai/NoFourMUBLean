import NoFourMUBs.StageC.Assembly
import QatlibOpenQuestions.OpenQuestions.MUB6.StageCSeed0Graph
import Mathlib.Data.Fintype.Sum
import Lean.Util.CollectAxioms

/-! Connect the exact seed-0 graph to the author's Stage C certificate field. -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.Joint

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover.Seed0

/-- The author's graph field on the 741 actual labels in seed 0. -/
theorem seed0_graph_field :
    NoFourMUBs.StageC.NoTwoCliques (fun a b : Fin 741 => (orth a).testBit b.val = true)
      (fun a b : Fin 741 => (cross a).testBit b.val = true) :=
  no_two_cliques (ι := Hadamard6.I6) (by decide)

run_cmd do
  for ax in ← Lean.collectAxioms ``seed0_graph_field do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in seed0_graph_field"

end QatlibOpenQuestions.MUB6.Joint
