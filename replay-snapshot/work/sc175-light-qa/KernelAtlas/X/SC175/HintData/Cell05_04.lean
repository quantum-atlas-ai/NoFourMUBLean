import KernelAtlas.X.SC175.HintParts.Cell05_04.Part020
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
open NoFourMUBs.KernelAtlas

noncomputable def hints : List Nat := suffix0

theorem original : hs_5_4 = hints :=
  (congrArg (unpackL 62 14266) lit0.symm).trans ok0

#print axioms original
run_cmd do
  for ax in ← Lean.collectAxioms ``original do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
