import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row513

private def oHint (j : Nat) : Nat := (if j < 749 then (if j < 639 then (if j = 638 then 0x76b45313123f7ff8650644f77606a64fe0e else 0) else (if j = 639 then 0x7434e2cf2d38fff89d0a4836d5eeb5509ff else 0)) else (if j < 750 then (if j = 749 then 0x4b1cda0b670062669a4d921e57ecc8f4d34 else 0) else (if j < 751 then (if j = 750 then 0x519d362bff24a027820789e05810fff1907 else 0) else (if j = 751 then 0x5d1f85cbff2ae2d795d680a1c7fd8de2cc7 else 0))))

private def uHint (j : Nat) : Nat := (if j < 625 then (if j < 622 then (if j = 620 then 0x800015fe668e510b02155ce5e840bab2e9a else 0) else (if j < 624 then (if j = 622 then 0x800015622988936c52115b65880c92c4e93 else 0) else (if j = 624 then 0x8000156e4586cf2cde1a56e6280486c829b else 0))) else (if j < 627 then (if j = 625 then 0x800014da0d82537d0a37592567d88acc695 else 0) else (if j < 629 then (if j = 627 then 0x8000159a24948ead39e75625b84085cae8f else 0) else (if j = 629 then 0x800014b5fc8b8ffe521053e5b7f062d9a92 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 513 oHint uHint (513+k)) 256 14 := by
  decide +kernel


theorem checked : Rows 513 514 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row513

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
