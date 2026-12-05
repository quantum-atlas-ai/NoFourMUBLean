import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row677

private def oHint (j : Nat) : Nat := (if j < 747 then (if j < 706 then (if j = 701 then 0x41141f283276735006f4a16075473b152b7 else 0) else (if j < 746 then (if j = 706 then 0x4514df10f14233900706a660a5770013ed2 else 0) else (if j = 746 then 0x3758da5ac5162fa15301c2de6432da0073f else 0))) else (if j < 748 then (if j = 747 then 0x47173b669b007072a2dab41df5bec90fef0 else 0) else (if j < 749 then (if j = 748 then 0x4097e9df3d0071a1f6b5c4dbb546cd04f17 else 0) else (if j = 749 then 0x469ab5f7ff10ab243285c19b856a9313f12 else 0))))

private def uHint (j : Nat) : Nat := (if j = 710 then 0x800018162e6f4d781f25b36f308dec7aa47 else 0)

private theorem pass000 :
    segment (fun k => checkPair 677 oHint uHint (677+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 677 oHint uHint (677+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 677 oHint uHint (677+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 677 oHint uHint (677+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 677 oHint uHint (677+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 677 oHint uHint (677+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 677 oHint uHint (677+k)) 96 10 := by
  decide +kernel


theorem checked : Rows 677 678 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row677

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
