import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row508

private def oHint (j : Nat) : Nat := (if j < 625 then (if j < 622 then (if j < 620 then (if j = 619 then 0x9034b72928ffe117f4e5cbcc97779475cd0 else 0) else (if j < 621 then (if j = 620 then 0x8835a6e10affde494ce5d74bf7bb6d7f0a0 else 0) else (if j = 621 then 0x90b4876519ffe27824c1cc0c678798750cd else 0))) else (if j < 623 then (if j = 622 then 0x963346b11cffe3980ce3bdcd97d7c76d8cd else 0) else (if j < 624 then (if j = 623 then 0x943477011affe11800fbc30e17c7bc6ccc1 else 0) else (if j = 624 then 0x8d7376851cffdf986915c28d27a7a479cbf else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0x8fb4066cf3ffdfa90519c00ec817bf704a1 else 0) else (if j < 627 then (if j = 626 then 0x8b350724e4ffdf2954eacd8d67df977749c else 0) else (if j = 627 then 0x8cf336d103ffe0a8c8efc38d37b39e79cc0 else 0))) else (if j < 630 then (if j < 629 then (if j = 628 then 0x9873473906ffe3476907b40ed7cbf167ccd else 0) else (if j = 629 then 0x923236450bffe108791ab60e77efc9728c3 else 0)) else (if j < 632 then (if j = 630 then 0x7dfc8a20e0ffd667a928f808e767b17b82b else 0) else (if j = 632 then 0x7b38972ce1ffd40a7154e64ba7d78482441 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 713 then (if j < 678 then (if j < 670 then (if j = 537 then 0x803816a9e755dadeb9bd65161561caffde4 else 0) else (if j < 671 then (if j = 670 then 0x803ff88b18a81214fdc26eade4f6a582186 else 0) else (if j = 671 then 0x803ff70f3a86de4581a273b0057a727a579 else 0))) else (if j < 680 then (if j = 678 then 0x80001fe8c73f69058e62a15a45a22575e6f else 0) else (if j < 684 then (if j = 680 then 0x80019ffcda3d2555a6879f9ae56a2078e74 else 0) else (if j = 684 then 0x800b4ffcce3c27260e5d961c961e127b256 else 0)))) else (if j < 717 then (if j < 715 then (if j = 713 then 0x800a3ffcfa442605325b959ca602107ca59 else 0) else (if j < 716 then (if j = 715 then 0x80001fd8cf4323062a869edbb4fe227c276 else 0) else (if j = 716 then 0x80025ffc9f43a5c66a709e9c05361d7be68 else 0))) else (if j < 723 then (if j < 718 then (if j = 717 then 0x80034ffcc448e6c5ce4c9adc555e1c7ce65 else 0) else (if j = 718 then 0x800beffcee3864f64a60945d75de0d7e256 else 0)) else (if j < 766 then (if j = 723 then 0x800cfffd043926762238929e05f6077ee4e else 0) else (if j = 766 then 0x80001909ab8b57f8f62a9a2149e1489656d else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 508 oHint uHint (508+k)) 272 3 := by
  decide +kernel


theorem checked : Rows 508 509 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row508

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
