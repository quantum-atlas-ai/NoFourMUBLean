import KernelAtlas.Seed2Check.CachedLabels.PilotRow0000
import KernelAtlas.Seed2Check.ScaledJoint.JointTable
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed2Check.ScaledJoint
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs
open NoFourMUBs.KernelAtlas.Seed2Check.CachedLabels (cache keepO keepU oHint uHint binding_eq original)
open NoFourMUBs.KernelAtlas.Seed2Check.DirectThreshold (radii radius_mem)

def fast (k : Nat) : Bool :=
  NoFourMUBs.KernelAtlas.ScaledJoint.rowDecisionInt tab cfg pq t2cfg tq2 labs2 cache keepO keepU 0 (0+k)
    (oHint (0+k)) (uHint (0+k)) table

theorem checked_fast : allNat 32 fast = true := by decide +kernel
private theorem nonnegS (L : Lab) : 0 ≤ labS L := by
  change 0 ≤ (L.sn:ℚ)/(2:ℚ)^30
  exact div_nonneg (Nat.cast_nonneg _) (by decide +kernel)
private theorem sumS (A B : Lab) : labS A + labS B = (((A.sn+B.sn : Nat):ℚ)/2^30) := by
  unfold labS
  push_cast
  ring

theorem original_checked (k : Nat) (hk : k < 32) : original k = true := by
  have h := allNat_spec checked_fast k hk
  let A := labs2.getD 0 labD
  let B := labs2.getD (0+k) labD
  have ha : A.sn ∈ radii := radius_mem 0 (by decide)
  have hb : B.sn ∈ radii := radius_mem (0+k) (by omega)
  change NoFourMUBs.KernelAtlas.ScaledJoint.rowDecisionInt tab cfg pq t2cfg tq2 labs2 cache keepO keepU 0 (0+k)
    (oHint (0+k)) (uHint (0+k)) table = true at h
  rw [NoFourMUBs.KernelAtlas.ScaledJoint.rowDecisionInt_eq tab cfg pq t2cfg tq2 labs2 cache keepO keepU 0 (0+k)
    (oHint (0+k)) (uHint (0+k)) table table_valid ha hb (sum_mem A.sn B.sn ha hb) positiveZ
    (nonnegS A) (nonnegS B) rfl rfl (sumS A B),
    CachedJoint.rowDecision_eq tab cfg pq t2cfg tq2 labs2 cache keepO keepU 0 (0+k)
      (oHint (0+k)) (uHint (0+k)) (binding_eq 0 (by decide) (by decide))
      (binding_eq (0+k) (by omega) (by omega))] at h
  exact h

#print axioms original_checked
run_cmd do
  for decl in [``checked_fast, ``original_checked] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.Seed2Check.ScaledJoint
