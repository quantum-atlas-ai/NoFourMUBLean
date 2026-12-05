import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row515

private def oHint (j : Nat) : Nat := (if j < 639 then (if j < 638 then (if j = 636 then 0x7834529f33437ff815084ab7c55af94c1d8 else 0) else (if j = 638 then 0x787452b304437ff8292a48b7c5aeb54e606 else 0)) else (if j < 750 then (if j = 639 then 0x75b5025f1d3d3ff869304bf7458ec64e9f9 else 0) else (if j < 751 then (if j = 750 then 0x459da90bea006086b625a41f6768e9d894e else 0) else (if j = 751 then 0x4f5f992be70063b679f99b2007914ad2515 else 0))))

private def uHint (j : Nat) : Nat := (if j < 624 then (if j < 552 then (if j = 548 then 0x800018e9d896d8d80a047da558dd80a496c else 0) else (if j = 552 then 0x800019e9e08616f909de81e4d8b182a895c else 0)) else (if j < 629 then (if j = 624 then 0x800015c24e8610dbf2206665d7a5119f295 else 0) else (if j = 629 then 0x8000151e0989d1cd4e1464e56780f3aca94 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 515 oHint uHint (515+k)) 256 12 := by
  decide +kernel


theorem checked : Rows 515 516 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row515

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
