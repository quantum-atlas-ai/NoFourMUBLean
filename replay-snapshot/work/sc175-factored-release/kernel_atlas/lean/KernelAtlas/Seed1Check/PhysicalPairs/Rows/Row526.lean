import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row526

private def oHint (j : Nat) : Nat := (if j < 555 then (if j < 540 then (if j < 538 then (if j = 537 then 0xb7d4b966b7a4d811029e00641a6b5959a42 else 0) else (if j < 539 then (if j = 538 then 0xbcd4f8c2e49a5a40a2b5006299fb6a57e6b else 0) else (if j = 539 then 0xbdd70972daa119a08a8c006329fb465be76 else 0))) else (if j < 542 then (if j < 541 then (if j = 540 then 0xba960986cda55b300a8a00626a5b545d258 else 0) else (if j = 541 then 0xc456d8daeb9358710ec8006299b75b54a97 else 0)) else (if j < 554 then (if j = 542 then 0xc057d8f6f1999cc006a101e139d75b5b286 else 0) else (if j = 554 then 0xbb14c8eaa9a19af0e2b000627a9b7d55a3a else 0)))) else (if j < 558 then (if j < 556 then (if j = 555 then 0xbb95c95e95a95c90628f0061cadf7158a35 else 0) else (if j < 557 then (if j = 556 then 0xc497a87af98d9b60bacf006149c37853691 else 0) else (if j = 557 then 0xc01468eeba9cdb2072c90060fa938154a54 else 0))) else (if j < 560 then (if j < 559 then (if j = 558 then 0xbf575932b5a25df0069803606a6f685a25f else 0) else (if j = 559 then 0xc8174882d2925ca06ae1005fba2f8a51284 else 0)) else (if j < 561 then (if j = 560 then 0xc2d5e87e9f9d1dd0b6c500602abb9f50a48 else 0) else (if j = 561 then 0xc296a91ea49cd9113ec300626a5f7351e62 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 658 then (if j < 576 then (if j = 575 then 0x800017766d945da8298472eaf945509818c else 0) else (if j < 578 then (if j = 576 then 0x8000167ea19bdbc9ed1d726b29653c98996 else 0) else (if j = 578 then 0x800017b65d9497b8a9c074ea8961599757f else 0))) else (if j < 671 then (if j < 670 then (if j = 658 then 0x80001715cf94904b36467564c981679f1a4 else 0) else (if j = 670 then 0x803ff85dd26d534623a32ca57792b1602dc else 0)) else (if j < 758 then (if j = 671 then 0x803ff759f6545d472f4432e6f81e995c6b2 else 0) else (if j = 758 then 0x80001968efa626c432a7981619d68044e39 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 526 oHint uHint (526+k)) 256 1 := by
  decide +kernel


theorem checked : Rows 526 527 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row526

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
