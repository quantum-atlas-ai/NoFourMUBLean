import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row516

private def oHint (j : Nat) : Nat := (if j < 639 then (if j = 638 then 0x8332a397144c7ff75cf64e74a5cf283e9e8 else 0) else (if j < 751 then (if j = 639 then 0x8173036332463ff78cf351f3f5b7413d9d6 else 0) else (if j = 751 then 0x4ddf4867ff03a3565614906187bce2e593a else 0)))

private def uHint (j : Nat) : Nat := (if j < 690 then (if j < 629 then (if j < 627 then (if j = 624 then 0x8000159e4e87cf5c4e21596687a111afe7c else 0) else (if j = 627 then 0x800015ca2d94cf0ca5ef58e607d90fb2e6f else 0)) else (if j < 635 then (if j = 629 then 0x800014ee068c903db61558260788edbca81 else 0) else (if j < 688 then (if j = 635 then 0x800012b7ab5d9f6949e167e507aad7595ed else 0) else (if j = 688 then 0x800013e3806f5f19019564e507bad65b1ef else 0)))) else (if j < 693 then (if j < 692 then (if j = 690 then 0x8000114763955c3a0daa6125480ada5c1df else 0) else (if j = 692 then 0x8000129b4d92d7da5da861645816b65fe00 else 0)) else (if j < 695 then (if j = 693 then 0x80001407297ddd09a9a1656457cac45e9f8 else 0) else (if j < 696 then (if j = 695 then 0x8000140a9aad5cd98d7c62e417fecf5f1ee else 0) else (if j = 696 then 0x8000125f56859d495dca65e477e6cf591f9 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 516 oHint uHint (516+k)) 256 11 := by
  decide +kernel


theorem checked : Rows 516 517 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row516

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
