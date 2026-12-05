import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row514

private def oHint (j : Nat) : Nat := (if j < 639 then (if j < 638 then (if j = 636 then 0x70f592732f39bff8ed053eba25ae9c59df2 else 0) else (if j = 638 then 0x7175729f01387ff90d233bb9e61a5461212 else 0)) else (if j < 750 then (if j = 639 then 0x6df632471931bff9552c3e3975fa6062206 else 0) else (if j < 751 then (if j = 750 then 0x491db81fff05a187120d9a1e479938e7cf0 else 0) else (if j = 751 then 0x541fd813ff082476e5df921f57a9a5da0c6 else 0))))

private def uHint (j : Nat) : Nat := (if j < 625 then (if j < 622 then (if j < 620 then (if j = 548 then 0x80001921cc99d957c2017b24495910aadbe else 0) else (if j = 620 then 0x80001622698e11ca921963e59854d29e6b7 else 0)) else (if j < 624 then (if j = 622 then 0x800015922b87545bf21262252810b3b0ead else 0) else (if j = 624 then 0x8000159e4885500c861b5da5c800abb42b2 else 0))) else (if j < 629 then (if j < 627 then (if j = 625 then 0x800015061081546ca23a6024e7d8b0b82ac else 0) else (if j = 627 then 0x800015ca27930f9cd9e85da53838abb62a6 else 0)) else (if j < 703 then (if j = 629 then 0x800014edfe8950fdf6105b2537e091c4ea6 else 0) else (if j = 703 then 0x800016a15dc3d9b8ea197fe0290d0231bf6 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 514 oHint uHint (514+k)) 256 13 := by
  decide +kernel


theorem checked : Rows 514 515 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row514

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
