import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row454

private def oHint (j : Nat) : Nat := (if j < 587 then (if j = 584 then 0x7470f31235e2001bd68127a8cb4e70b18d4 else 0) else (if j < 724 then (if j = 587 then 0x81ecc50e18c50018f74a33e93a0e49b310c else 0) else (if j = 724 then 0x6971b3838c491af862b66818b9ffff638ca else 0)))

private def uHint (j : Nat) : Nat := (if j < 519 then (if j < 495 then (if j < 492 then (if j < 491 then (if j = 488 then 0x803806e7ff679744f9f072b93645a7601eb else 0) else (if j = 491 then 0x8038476bff639a54b9c0743a6631905d9f7 else 0)) else (if j < 493 then (if j = 492 then 0x80375807ff5b97449df170f906659d681d6 else 0) else (if j = 493 then 0x8037073fff60d525b1ec71f8d685a5645d5 else 0))) else (if j < 497 then (if j < 496 then (if j = 495 then 0x8036e637ff731894b1ed7538b641bc619d0 else 0) else (if j = 496 then 0x80362643ff75d455120b72b7f659cb665be else 0)) else (if j < 510 then (if j = 497 then 0x8036e707ff645844c5f47437e675b265dcc else 0) else (if j = 510 then 0x800015dd4d81decf557a4ee7969a9a74638 else 0)))) else (if j < 622 then (if j < 620 then (if j < 619 then (if j = 519 then 0x80001be59f5b6004b6cdaf9c2639f65ce89 else 0) else (if j = 619 then 0x800019968752709411d07f2bc4f17879aad else 0)) else (if j < 621 then (if j = 620 then 0x800018e68a686aa44def806a9535817ae9c else 0) else (if j = 621 then 0x800019e27c5eaf541da882ab04f17a786ae else 0))) else (if j < 628 then (if j < 623 then (if j = 622 then 0x800018da4354f0c569dc7c6a55596985299 else 0) else (if j = 623 then 0x800018a6454b3454b602796ab529718769a else 0)) else (if j < 670 then (if j = 628 then 0x800018d1fa49b5d5a9f17829b5516d8e28e else 0) else (if j < 671 then (if j = 670 then 0x80001a11dd6e6a871d76975875a65a686bb else 0) else (if j = 671 then 0x800018e5e74df867215c97971566795eaeb else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 454 oHint uHint (454+k)) 320 9 := by
  decide +kernel


theorem checked : Rows 454 455 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row454

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
