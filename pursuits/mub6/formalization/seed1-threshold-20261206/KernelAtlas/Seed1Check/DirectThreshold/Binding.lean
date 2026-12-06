import KernelAtlas.Seed1Check.DirectThreshold.Radius0000
import KernelAtlas.Seed1Check.DirectThreshold.Radius0064
import KernelAtlas.Seed1Check.DirectThreshold.Radius0128
import KernelAtlas.Seed1Check.DirectThreshold.Radius0192
import KernelAtlas.Seed1Check.DirectThreshold.Radius0256
import KernelAtlas.Seed1Check.DirectThreshold.Radius0320
import KernelAtlas.Seed1Check.DirectThreshold.Radius0384
import KernelAtlas.Seed1Check.DirectThreshold.Radius0448
import KernelAtlas.Seed1Check.DirectThreshold.Radius0512
import KernelAtlas.Seed1Check.DirectThreshold.Radius0576
import KernelAtlas.Seed1Check.DirectThreshold.Radius0640
import KernelAtlas.Seed1Check.DirectThreshold.Radius0704
import KernelAtlas.Seed1Check.DirectThreshold.Radius0768
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.DirectThreshold
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas.DirectThreshold (Threshold Valid)
theorem radius_mem (i : Nat) (hi : i < 783) : (labs2.getD i labD).sn ∈ radii := by
  by_cases h0000 : i < 64
  · have h := allNat_spec checked0000 (i-0) (by omega)
    rw [show 0+(i-0)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0064 : i < 128
  · have h := allNat_spec checked0064 (i-64) (by omega)
    rw [show 64+(i-64)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0128 : i < 192
  · have h := allNat_spec checked0128 (i-128) (by omega)
    rw [show 128+(i-128)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0192 : i < 256
  · have h := allNat_spec checked0192 (i-192) (by omega)
    rw [show 192+(i-192)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0256 : i < 320
  · have h := allNat_spec checked0256 (i-256) (by omega)
    rw [show 256+(i-256)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0320 : i < 384
  · have h := allNat_spec checked0320 (i-320) (by omega)
    rw [show 320+(i-320)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0384 : i < 448
  · have h := allNat_spec checked0384 (i-384) (by omega)
    rw [show 384+(i-384)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0448 : i < 512
  · have h := allNat_spec checked0448 (i-448) (by omega)
    rw [show 448+(i-448)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0512 : i < 576
  · have h := allNat_spec checked0512 (i-512) (by omega)
    rw [show 512+(i-512)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0576 : i < 640
  · have h := allNat_spec checked0576 (i-576) (by omega)
    rw [show 576+(i-576)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0640 : i < 704
  · have h := allNat_spec checked0640 (i-640) (by omega)
    rw [show 640+(i-640)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0704 : i < 768
  · have h := allNat_spec checked0704 (i-704) (by omega)
    rw [show 704+(i-704)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0768 : i < 783
  · have h := allNat_spec checked0768 (i-768) (by omega)
    rw [show 768+(i-768)=i by omega] at h
    exact of_decide_eq_true h
  omega

theorem valid_for (i j : Nat) (hi : i < 783) (hj : j < 783) :
    Valid tab pq ((labs2.getD i labD).sn+(labs2.getD j labD).sn)
      (cuts ((labs2.getD i labD).sn+(labs2.getD j labD).sn)) :=
  valid_of_radii _ _ (radius_mem i hi) (radius_mem j hj)

#print axioms valid_for
run_cmd do
  for ax in ← Lean.collectAxioms ``valid_for do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed1Check.DirectThreshold
