import MUB6Joint.FirstArithmetic.Data
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.HintSteps
open NoFourMUBs.KernelAtlas

/-- A successful left traversal passes precisely its remaining hints to the right traversal. -/
theorem bind_some {α β : Type*} {x : Option α} {next : α → Option β} {mid : α} {out : β}
    (left : x = some mid) (right : next mid = some out) : x.bind next = some out := by
  rw [left]
  exact right

/-- When neither test rejects the parent, the original binary traversal uses all 32 children. -/
theorem descend {c : Cfg} {t : T2Cfg} {leafOK : LeafFnH} {d : ℕ} {v : V12}
    {a b g e f : CT} {hs out : List ℕ}
    (direct : rejectB c (c.lv (d+1)) v = false)
    (tangent : tang2B c t (d+1) (hd hs) v (rowv c.W0 a b g e f) = false)
    (children : kidsH c.W0 (binL c t leafOK d) a b g e f (tl hs) = some out) :
    binL c t leafOK (d+1) v a b g e f hs = some out := by
  unfold binL at children ⊢
  change stepH c t d _ v a b g e f hs = some out
  simpa only [stepH, direct, tangent, Bool.cond_false] using children

run_cmd do
  for decl in #[``bind_some, ``descend] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.HintSteps
