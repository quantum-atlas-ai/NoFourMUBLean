import KernelAtlas.Seed1Check.CachedLabels.Check0000
import KernelAtlas.Seed1Check.CachedLabels.Check0032
import KernelAtlas.Seed1Check.CachedLabels.Check0064
import KernelAtlas.Seed1Check.CachedLabels.Check0096
import KernelAtlas.Seed1Check.CachedLabels.Check0128
import KernelAtlas.Seed1Check.CachedLabels.Check0160
import KernelAtlas.Seed1Check.CachedLabels.Check0192
import KernelAtlas.Seed1Check.CachedLabels.Check0224
import KernelAtlas.Seed1Check.CachedLabels.Check0256
import KernelAtlas.Seed1Check.CachedLabels.Check0288
import KernelAtlas.Seed1Check.CachedLabels.Check0320
import KernelAtlas.Seed1Check.CachedLabels.Check0352
import KernelAtlas.Seed1Check.CachedLabels.Check0384
import KernelAtlas.Seed1Check.CachedLabels.Check0416
import KernelAtlas.Seed1Check.CachedLabels.Check0448
import KernelAtlas.Seed1Check.CachedLabels.Check0480
import KernelAtlas.Seed1Check.CachedLabels.Check0512
import KernelAtlas.Seed1Check.CachedLabels.Check0544
import KernelAtlas.Seed1Check.CachedLabels.Check0576
import KernelAtlas.Seed1Check.CachedLabels.Check0608
import KernelAtlas.Seed1Check.CachedLabels.Check0640
import KernelAtlas.Seed1Check.CachedLabels.Check0672
import KernelAtlas.Seed1Check.CachedLabels.Check0704
import KernelAtlas.Seed1Check.CachedLabels.Check0736
import KernelAtlas.Seed1Check.CachedLabels.Check0768
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.CachedLabels
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas.CachedJoint (Packed pack labelData)
theorem binding_eq (i : Nat) (hl : 0≤i) (hh : i<783) :
    cache i = pack (labelData tab cfg t2cfg (labs2.getD i labD)) := by
  by_cases h0000 : i < 32
  · have h := allNat_spec checked0000 (i-0) (by omega)
    rw [show 0+(i-0)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0032 : i < 64
  · have h := allNat_spec checked0032 (i-32) (by omega)
    rw [show 32+(i-32)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0064 : i < 96
  · have h := allNat_spec checked0064 (i-64) (by omega)
    rw [show 64+(i-64)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0096 : i < 128
  · have h := allNat_spec checked0096 (i-96) (by omega)
    rw [show 96+(i-96)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0128 : i < 160
  · have h := allNat_spec checked0128 (i-128) (by omega)
    rw [show 128+(i-128)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0160 : i < 192
  · have h := allNat_spec checked0160 (i-160) (by omega)
    rw [show 160+(i-160)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0192 : i < 224
  · have h := allNat_spec checked0192 (i-192) (by omega)
    rw [show 192+(i-192)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0224 : i < 256
  · have h := allNat_spec checked0224 (i-224) (by omega)
    rw [show 224+(i-224)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0256 : i < 288
  · have h := allNat_spec checked0256 (i-256) (by omega)
    rw [show 256+(i-256)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0288 : i < 320
  · have h := allNat_spec checked0288 (i-288) (by omega)
    rw [show 288+(i-288)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0320 : i < 352
  · have h := allNat_spec checked0320 (i-320) (by omega)
    rw [show 320+(i-320)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0352 : i < 384
  · have h := allNat_spec checked0352 (i-352) (by omega)
    rw [show 352+(i-352)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0384 : i < 416
  · have h := allNat_spec checked0384 (i-384) (by omega)
    rw [show 384+(i-384)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0416 : i < 448
  · have h := allNat_spec checked0416 (i-416) (by omega)
    rw [show 416+(i-416)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0448 : i < 480
  · have h := allNat_spec checked0448 (i-448) (by omega)
    rw [show 448+(i-448)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0480 : i < 512
  · have h := allNat_spec checked0480 (i-480) (by omega)
    rw [show 480+(i-480)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0512 : i < 544
  · have h := allNat_spec checked0512 (i-512) (by omega)
    rw [show 512+(i-512)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0544 : i < 576
  · have h := allNat_spec checked0544 (i-544) (by omega)
    rw [show 544+(i-544)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0576 : i < 608
  · have h := allNat_spec checked0576 (i-576) (by omega)
    rw [show 576+(i-576)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0608 : i < 640
  · have h := allNat_spec checked0608 (i-608) (by omega)
    rw [show 608+(i-608)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0640 : i < 672
  · have h := allNat_spec checked0640 (i-640) (by omega)
    rw [show 640+(i-640)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0672 : i < 704
  · have h := allNat_spec checked0672 (i-672) (by omega)
    rw [show 672+(i-672)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0704 : i < 736
  · have h := allNat_spec checked0704 (i-704) (by omega)
    rw [show 704+(i-704)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0736 : i < 768
  · have h := allNat_spec checked0736 (i-736) (by omega)
    rw [show 736+(i-736)=i by omega] at h
    exact of_decide_eq_true h
  by_cases h0768 : i < 783
  · have h := allNat_spec checked0768 (i-768) (by omega)
    rw [show 768+(i-768)=i by omega] at h
    exact of_decide_eq_true h
  omega
#print axioms binding_eq
run_cmd do
  for ax in ← Lean.collectAxioms ``binding_eq do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed1Check.CachedLabels
