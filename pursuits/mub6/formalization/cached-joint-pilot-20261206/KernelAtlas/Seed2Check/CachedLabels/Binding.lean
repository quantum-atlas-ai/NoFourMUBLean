import KernelAtlas.Seed2Check.CachedLabels.Check0000
import KernelAtlas.Seed2Check.CachedLabels.Check0008
import KernelAtlas.Seed2Check.CachedLabels.Check0016
import KernelAtlas.Seed2Check.CachedLabels.Check0024
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed2Check.CachedLabels
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs
open NoFourMUBs.KernelAtlas.CachedJoint (Packed pack labelData)
theorem binding_eq (i : Nat) (hl : 0≤i) (hh : i<32) :
    cache i = pack (labelData tab cfg t2cfg (labs2.getD i labD)) := by
  by_cases h0000 : i < 8
  · have h := allNat_spec checked0000 (i-0) (by omega)
    rw [show 0+(i-0)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0008 : i < 16
  · have h := allNat_spec checked0008 (i-8) (by omega)
    rw [show 8+(i-8)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0016 : i < 24
  · have h := allNat_spec checked0016 (i-16) (by omega)
    rw [show 16+(i-16)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0024 : i < 32
  · have h := allNat_spec checked0024 (i-24) (by omega)
    rw [show 24+(i-24)=i by omega] at h
    exact of_decide_eq_true h
  omega
#print axioms binding_eq
run_cmd do
  for ax in ← Lean.collectAxioms ``binding_eq do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed2Check.CachedLabels
