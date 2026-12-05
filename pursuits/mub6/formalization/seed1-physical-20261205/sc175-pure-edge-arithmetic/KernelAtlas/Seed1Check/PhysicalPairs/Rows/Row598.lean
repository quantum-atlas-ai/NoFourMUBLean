import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row598

private def oHint (j : Nat) : Nat := (if j < 639 then (if j = 638 then 0x78f482dee7413ff8d5193cf965e6875c203 else 0) else (if j < 750 then (if j = 639 then 0x75f5528efd3afff919203f78d5c6965d5f7 else 0) else (if j = 750 then 0x449ec86bff03a146c618999f079927df919 else 0)))

private def uHint (j : Nat) : Nat := (if j < 629 then (if j < 625 then (if j < 624 then (if j = 620 then 0x8000161e5a8ad1dada24616447dcfba2eba else 0) else (if j = 624 then 0x800015963b828fecc2295aa4978cd2b6abe else 0)) else (if j < 627 then (if j = 625 then 0x80001502067f13fcde445ce3e76cd4b9eba else 0) else (if j = 627 then 0x800015c618904f8d11f65aa407c8d4b82b2 else 0))) else (if j < 705 then (if j < 703 then (if j = 629 then 0x800014e9f38710ae261e57a42774b8c56b8 else 0) else (if j = 703 then 0x800016b568bf1998f21c7f9c9851583bbe1 else 0)) else (if j < 731 then (if j = 705 then 0x80026a98c5ad1887d66687db88193c3a7ff else 0) else (if j = 731 then 0x800017de7a5c65c63230a61a85e21e29783 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 598 oHint uHint (598+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 598 oHint uHint (598+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 598 oHint uHint (598+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 598 oHint uHint (598+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 598 oHint uHint (598+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 598 oHint uHint (598+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 598 oHint uHint (598+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 598 oHint uHint (598+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 598 oHint uHint (598+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 598 oHint uHint (598+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 598 oHint uHint (598+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 598 oHint uHint (598+k)) 176 9 := by
  decide +kernel


theorem checked : Rows 598 599 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row598

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
