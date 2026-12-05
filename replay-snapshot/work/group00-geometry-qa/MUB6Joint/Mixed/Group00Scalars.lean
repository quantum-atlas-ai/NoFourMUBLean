import MUB6Joint.Mixed.WholeBallBudgets.Seed2346
import MUB6Joint.Mixed.WholeBallBudgets.Seed2569
import MUB6Joint.Mixed.WholeBallBudgets.Seed2598
import MUB6Joint.Mixed.WholeBallBudgets.Seed2634
import Lean.Util.CollectAxioms

namespace MUB6Joint.MixedFourier.Group00Scalars
run_cmd do
  for decl in #[``checked2346, ``checked2569, ``checked2598, ``checked2634] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier.Group00Scalars
