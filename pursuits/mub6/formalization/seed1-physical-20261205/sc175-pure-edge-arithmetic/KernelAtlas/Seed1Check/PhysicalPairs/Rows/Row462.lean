import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row462

private def oHint (j : Nat) : Nat := (if j < 625 then (if j < 622 then (if j < 620 then (if j = 619 then 0x93f6073102ffe4284cbfd3cb370b9d708ee else 0) else (if j < 621 then (if j = 620 then 0x8b7706f0e2ffe149acbde00ab74f71798bf else 0) else (if j = 621 then 0x93f5d77ceeffe5988c97d50b17239b704ea else 0))) else (if j < 623 then (if j = 622 then 0x99f496b8f0ffe6c860c1c60c078bd2694e0 else 0) else (if j < 624 then (if j = 623 then 0x98b5b6fcf2ffe42850dcca0ca773ca67cd9 else 0) else (if j = 624 then 0x9074e688f3ffe2a8bcf4ca4ba747af75cd6 else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0x93757668c5ffe2c958fec78d27cfcc6c0b2 else 0) else (if j < 627 then (if j = 626 then 0x8e766738b4ffe259b8c7d60bf7879c72cb6 else 0) else (if j = 627 then 0x8f34c6ecd3ffe3c930cacc8bc753a475cd5 else 0))) else (if j < 630 then (if j < 629 then (if j = 628 then 0x9c748740daffe657b4ebba8d578bfe648de else 0) else (if j = 629 then 0x94b3b650dcffe428d0fcbe0ce79fd56f0d1 else 0)) else (if j < 632 then (if j = 630 then 0x82bd5a5cc4fbd977d109ffc777079e79456 else 0) else (if j = 632 then 0x7e79f73cc1ffd61ac137f049f7837b7f85d else 0)))))

private def uHint (j : Nat) : Nat := (if j < 715 then (if j < 678 then (if j < 670 then (if j = 486 then 0x80001885b4c0d7250a6e839ee4aee3492bd else 0) else (if j < 671 then (if j = 670 then 0x803ff89309ab91a585a667ecd4ded182988 else 0) else (if j = 671 then 0x803ff7132c8a5e15fd846daed562a17a57a else 0))) else (if j < 680 then (if j = 678 then 0x8000dffcaf406985866ba01b850a5463e9f else 0) else (if j < 713 then (if j = 680 then 0x8002affcc93e65c5a28e9d9c34e64b682a0 else 0) else (if j = 713 then 0x800afffceb4566452e62941db59a316fa7c else 0)))) else (if j < 718 then (if j < 716 then (if j = 715 then 0x8000affcbb4223961e8f9d1ce46a4d6b6a6 else 0) else (if j < 717 then (if j = 716 then 0x80035ffc8e44664662789c9d24b6476be94 else 0) else (if j = 717 then 0x80044ffcb548e725d254991d84de446ce90 else 0))) else (if j < 723 then (if j = 718 then 0x800c9ffce13925564665929e75762d71678 else 0) else (if j < 758 then (if j = 723 then 0x800d9ffcf639a6c61e3f911ef5922672a6f else 0) else (if j = 758 then 0x80001955d891dc854e6f8b65167e5161208 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 462 oHint uHint (462+k)) 320 1 := by
  decide +kernel


theorem checked : Rows 462 463 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row462

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
