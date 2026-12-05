module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierAtlasRadius
import Lean.Util.CollectAxioms

/-! The precise published binary edge radius and the original checker normalization.
oq_supports: mub6
-/

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.FourierAtlasRadius

example : (7/40 : ℝ) - 3152519739159347 / 18014398509481984 = 1 / 90071992547409920 := margin
example : checkerPhase = edgePhase := phase_eq

run_cmd do
  for n in [``margin,``phase_eq,``zero_winding,``at_edge] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"
