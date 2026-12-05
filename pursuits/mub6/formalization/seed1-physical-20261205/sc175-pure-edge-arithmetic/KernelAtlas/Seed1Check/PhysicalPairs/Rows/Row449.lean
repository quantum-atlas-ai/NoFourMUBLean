import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row449

private def oHint (j : Nat) : Nat := (if j = 724 then 0x5130c087ff6c1639a6755d988c0fc88a410 else 0)

private def uHint (j : Nat) : Nat := (if j < 598 then (if j < 516 then (if j < 514 then (if j = 510 then 0x800015f5507fdf4ee98d57a526aaba76a0f else 0) else (if j < 515 then (if j = 514 then 0x80001b35ac639d65b6b5b619067e0f51ea4 else 0) else (if j = 515 then 0x80001b65a757a795ae40bbd826720549ec5 else 0))) else (if j < 517 then (if j = 516 then 0x800019e5dd526cc8757bb9d91695de446f1 else 0) else (if j < 519 then (if j = 517 then 0x80001af9985c6d8701a5be97f679f5462d9 else 0) else (if j = 519 then 0x80001c598457a1545edbbdd7264e264c6af else 0)))) else (if j < 670 then (if j < 619 then (if j = 598 then 0x80001b957756e12612b2b8d7f666154cebd else 0) else (if j < 623 then (if j = 619 then 0x8000198a7a56ef1445d783293579b472a84 else 0) else (if j = 623 then 0x800018a63d507284da087e6815b1a67de7d else 0))) else (if j < 671 then (if j = 670 then 0x80001a29cd6aabc7157c941575aa86696c8 else 0) else (if j < 723 then (if j = 671 then 0x800018f1d6487a17256394d36572ad5fef6 else 0) else (if j = 723 then 0x80030bdc01b925a466ae9f99976a2b2534b else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 449 oHint uHint (449+k)) 320 14 := by
  decide +kernel


theorem checked : Rows 449 450 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row449

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
