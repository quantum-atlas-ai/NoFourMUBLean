import KernelAtlas.SC175Replay.Numerics
import MUB6Joint.FirstArithmetic.Labels
import Lean.Elab.Command

set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
namespace MUB6Joint.HintOwners
open NoFourMUBs.KernelAtlas QatlibOpenQuestions.MUB6
open QatlibOpenQuestions.MUB6.StageCRefinedTree

noncomputable def ticks (a b c d e' : CT) : Ticks := ![(a.k:ℤ),b.k,c.k,d.k,e'.k]

noncomputable def hinted : ℕ → LeafFn := fun h _ a b c d e' =>
  decide (h % 4 = 3) && Seed0HintOwner.tagged (h / 4) (ticks a b c d e')

end MUB6Joint.HintOwners
end
