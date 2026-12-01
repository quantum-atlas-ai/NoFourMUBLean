module

public import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasTaoGram
import Lean.Util.CollectAxioms

public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
open scoped Matrix
open QatlibDev.OpenQuestions.MUB6.TaoGram

namespace Qatlib.Tests.MUB6AtlasTaoGram

example (x : Site → ℝ)
    (hr : ∀ r, ∑ c, x (r, c) = 0) (hc : ∀ c, ∑ r, x (r, c) = 0) :
    9 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realMatrix rowPairGram *ᵥ x) := tao_rowPair_gap x hr hc

run_cmd
  for ax in (← Lean.collectAxioms ``tao_rowPair_gap) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in the Tao Gram lower bound"

end Qatlib.Tests.MUB6AtlasTaoGram
