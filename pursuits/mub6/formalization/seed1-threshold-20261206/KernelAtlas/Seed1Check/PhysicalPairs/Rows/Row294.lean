import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row294

private def oHint (j : Nat) : Nat := (if j < 471 then (if j < 420 then (if j < 385 then (if j < 329 then (if j = 315 then 0xb1ef8633e44630d5d8e543efb604019c7fb else 0) else (if j < 384 then (if j = 329 then 0x99b2376b72451d15ee4362ee55284580bff else 0) else (if j = 384 then 0x357553180996e06ef3246847cffd0c7c6f9 else 0))) else (if j < 387 then (if j < 386 then (if j = 385 then 0x3574f3841f981f3ecf0a61c71ffd257bf06 else 0) else (if j = 386 then 0x2df422584e8f1e8f67326d04fffd0b7e30d else 0)) else (if j < 388 then (if j = 387 then 0x3133c3444b945e3edf0a69c65ffd127eef8 else 0) else (if j = 388 then 0x2e7562f00192612efb3a6b075fd0f37af21 else 0)))) else (if j < 467 then (if j < 421 then (if j = 420 then 0x6ef2c9870c305677468ca26873e49259fff else 0) else (if j < 466 then (if j = 421 then 0x7372890b2030d1a796d096a9f420a4577ff else 0) else (if j = 466 then 0x3231630454995ddebf0c6b06dffd4073ae9 else 0))) else (if j < 469 then (if j < 468 then (if j = 467 then 0x2cf382e80a99208ebb3367070ffd186fb31 else 0) else (if j = 468 then 0x30b30378099be09e37226988effd0973f06 else 0)) else (if j < 470 then (if j = 469 then 0x2e7273543c995ece67166606effd2372f1e else 0) else (if j = 470 then 0x293162346d909d9f3b316c841ffd3272724 else 0))))) else (if j < 653 then (if j < 474 then (if j < 472 then (if j = 471 then 0x2aeff2708c921cdf0b1571849ffd3376af4 else 0) else (if j < 473 then (if j = 472 then 0x277512f00c93a0ee8b4b68067ffcde75b5a else 0) else (if j = 473 then 0x29f2720c3494dfef0f4772868ffcfd73f14 else 0))) else (if j < 476 then (if j < 475 then (if j = 474 then 0x28f212bc51949f2e57397086bffcea76723 else 0) else (if j = 475 then 0x25b0417c7890dededb5575c50ffcfb73725 else 0)) else (if j < 582 then (if j = 476 then 0x28b0a274459b1f6e1f466c86fffd056cb3a else 0) else (if j = 582 then 0x7f448e992c5c06be71aadc53559844ffdbb else 0)))) else (if j < 660 then (if j < 657 then (if j = 653 then 0x8b089dfd585f47cda5bdc615c5e071ffdae else 0) else (if j < 659 then (if j = 657 then 0x940b3d8d7468890db97fbb57c55876ffdd4 else 0) else (if j = 659 then 0x7c7b8080e094a44b9f8d2d558ffd859fdef else 0))) else (if j < 663 then (if j < 661 then (if j = 660 then 0x74bbf004f399a25ae3d22c93eff17595a49 else 0) else (if j = 661 then 0x75bbf004f895a3db47ac30d61fe15d97e2a else 0)) else (if j < 669 then (if j = 663 then 0x857e50b0c48a274c93592a556ffd52ba9c8 else 0) else (if j = 669 then 0x79bd402d0190e5dbc36d31561ffd41a71fe else 0))))))

private def uHint (j : Nat) : Nat := (if j < 434 then (if j < 345 then (if j < 342 then (if j < 340 then (if j = 338 then 0x803ff68e65661febd963a9d8c7bd296771a else 0) else (if j < 341 then (if j = 340 then 0x803ff7feb9599a7bbd40a99677dd4f68b0c else 0) else (if j = 341 then 0x803ff622065e631c919bad58e8450a66b0d else 0))) else (if j < 343 then (if j = 342 then 0x803ff7725044dfdcd186abd748512e63712 else 0) else (if j < 344 then (if j = 343 then 0x803ff66a945b5adc9189b1d6f81542616fe else 0) else (if j = 344 then 0x803ff7a264505e7bf985a45847c54d5f732 else 0)))) else (if j < 427 then (if j < 346 then (if j = 345 then 0x803ff69ada5a9b6c7d33acd7c79d4562b1b else 0) else (if j < 425 then (if j = 346 then 0x803ff79676499a0c51c1aa56d825645b315 else 0) else (if j = 425 then 0x803bcffd66561ec80d5cf9db05f2142de1f else 0))) else (if j < 430 then (if j = 427 then 0x803d4fe8f17cd9877dadffda15b25724e0a else 0) else (if j < 432 then (if j = 430 then 0x803c0ffcef6e1ca7f198fa1b55e63926a18 else 0) else (if j = 432 then 0x803c4ffcd57a97e879a9f99b05ce4b22a24 else 0))))) else (if j < 541 then (if j < 536 then (if j < 435 then (if j = 434 then 0x803dcffcb77f9857c5d7fe1ab5ce5922a0a else 0) else (if j < 438 then (if j = 435 then 0x803c6ffc8782594831d3f81bf5e2501fa1e else 0) else (if j = 438 then 0x803e8fd456a593a74a0effda7592891a20c else 0))) else (if j < 537 then (if j = 536 then 0x800016265abc11784204a1db39b4d56bed7 else 0) else (if j < 538 then (if j = 537 then 0x803ffc16095893952b0f5daba7c991afd90 else 0) else (if j = 538 then 0x803ffabddb4c1be53b3b622b480d70b5181 else 0)))) else (if j < 630 then (if j < 571 then (if j = 541 then 0x803ffa056a5b1e35e74d682bf80d63b2975 else 0) else (if j < 573 then (if j = 571 then 0x8036a6558cffe0d5c96477d9ee45f44f9be else 0) else (if j = 573 then 0x8037672182ffe104dd7475d8ee92014f9b6 else 0))) else (if j < 778 then (if j < 631 then (if j = 630 then 0x80001735f064eed58e646622d636da815ce else 0) else (if j = 631 then 0x800018a9df40f43769db6562e64ae681dbe else 0)) else (if j < 780 then (if j = 778 then 0x800018314d7da005ab467a56da0a55889ae else 0) else (if j = 780 then 0x800018015a8ce1751b157ad6ba2657845b6 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 0 16 := by
  exact threshold_segment 294 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 16 16 := by
  exact threshold_segment 294 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 32 16 := by
  exact threshold_segment 294 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 48 16 := by
  exact threshold_segment 294 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 64 16 := by
  exact threshold_segment 294 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 80 16 := by
  exact threshold_segment 294 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 96 16 := by
  exact threshold_segment 294 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 112 16 := by
  exact threshold_segment 294 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 128 16 := by
  exact threshold_segment 294 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 144 16 := by
  exact threshold_segment 294 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 160 16 := by
  exact threshold_segment 294 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 176 16 := by
  exact threshold_segment 294 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 192 16 := by
  exact threshold_segment 294 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 208 16 := by
  exact threshold_segment 294 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 224 16 := by
  exact threshold_segment 294 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 240 16 := by
  exact threshold_segment 294 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 256 16 := by
  exact threshold_segment 294 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 272 16 := by
  exact threshold_segment 294 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 288 16 := by
  exact threshold_segment 294 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 304 16 := by
  exact threshold_segment 294 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 320 16 := by
  exact threshold_segment 294 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 336 16 := by
  exact threshold_segment 294 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 352 16 := by
  exact threshold_segment 294 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 368 16 := by
  exact threshold_segment 294 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 384 16 := by
  exact threshold_segment 294 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 400 16 := by
  exact threshold_segment 294 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 416 16 := by
  exact threshold_segment 294 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 432 16 := by
  exact threshold_segment 294 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 448 16 := by
  exact threshold_segment 294 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 464 16 := by
  exact threshold_segment 294 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 294 oHint uHint (294+k)) 480 9 := by
  exact threshold_segment 294 oHint uHint 480 9 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 294 295 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row294

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
