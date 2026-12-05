import KernelAtlas.X.SC175.HintParts.Cell03_11.Part005
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_11
open NoFourMUBs.KernelAtlas

noncomputable def hints : List Nat := suffix0

theorem original : hs_3_11 = hints :=
  (congrArg (unpackL 62 4644) lit0.symm).trans ok0

#print axioms original
run_cmd do
  for ax in ← Lean.collectAxioms ``original do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.Replay03_11
