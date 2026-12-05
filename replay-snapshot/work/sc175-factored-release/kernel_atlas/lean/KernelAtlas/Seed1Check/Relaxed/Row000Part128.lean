import KernelAtlas.Seed1Check.Relaxed.Row000Hints
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.Relaxed
open NoFourMUBs.KernelAtlas


/-- The original seed 1 physical pair tests for the first row in this index range. -/
theorem pass128 :
    allNat 16 (fun k => checkPair 0 hintO hintU (128 + k)) = true := by decide +kernel

#print axioms pass128
run_cmd do
  for ax in ← Lean.collectAxioms ``pass128 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed1Check.Relaxed
