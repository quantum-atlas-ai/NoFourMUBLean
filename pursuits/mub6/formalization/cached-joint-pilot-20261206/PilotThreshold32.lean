import KernelAtlas.Seed2Check.CachedLabels.PilotRow0000
import KernelAtlas.Seed2Check.DirectThreshold.Binding
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

namespace NoFourMUBs.KernelAtlas.Seed2Check.DirectThreshold

open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs
open NoFourMUBs.KernelAtlas.Seed2Check.CachedLabels (cache keepO keepU oHint uHint binding_eq original)

def thresholdFast (k : Nat) : Bool :=
  NoFourMUBs.KernelAtlas.DirectThreshold.rowDecision tab cfg pq t2cfg tq2 labs2 cache cuts
    keepO keepU 0 (0+k) (oHint (0+k)) (uHint (0+k))

theorem checked_fast : allNat 32 thresholdFast = true := by decide +kernel

theorem original_checked (k : Nat) (hk : k<32) : original k = true := by
  have h := allNat_spec checked_fast k hk
  change NoFourMUBs.KernelAtlas.DirectThreshold.rowDecision tab cfg pq t2cfg tq2 labs2 cache cuts
    keepO keepU 0 (0+k) (oHint (0+k)) (uHint (0+k)) = true at h
  rw [NoFourMUBs.KernelAtlas.DirectThreshold.rowDecision_eq tab cfg pq t2cfg tq2 labs2 cache cuts
    keepO keepU 0 (0+k) (oHint (0+k)) (uHint (0+k)) (valid_for 0 (0+k) (by decide) (by omega)),
    CachedJoint.rowDecision_eq tab cfg pq t2cfg tq2 labs2 cache keepO keepU 0 (0+k)
      (oHint (0+k)) (uHint (0+k)) (binding_eq 0 (by decide) (by decide))
      (binding_eq (0+k) (by omega) (by omega))] at h
  exact h

#print axioms original_checked
run_cmd do
  for ax in ← Lean.collectAxioms ``original_checked do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed2Check.DirectThreshold
