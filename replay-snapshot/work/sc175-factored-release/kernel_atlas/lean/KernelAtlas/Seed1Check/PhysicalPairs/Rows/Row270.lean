import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row270

private def oHint (j : Nat) : Nat := (if j < 727 then (if j < 504 then (if j < 447 then (if j < 445 then (if j = 444 then 0x6ad1fbce1ea1c36b3963ec5920064ca75d4 else 0) else (if j < 446 then (if j = 445 then 0x6c919bee1ba1818b2583ee18900653a75cf else 0) else (if j = 446 then 0x6cd15c75ea9cc35b896fecd8d00644ab5ce else 0))) else (if j < 456 then (if j < 448 then (if j = 447 then 0x6dd14bee0ca5c38b2d60ee58900654a95c6 else 0) else (if j = 448 then 0x6f514c9e029fc2fb1562e719300648acdd5 else 0)) else (if j < 457 then (if j = 456 then 0x7250dcce01a3807b0d73ea18500653ae1c8 else 0) else (if j = 457 then 0x71112c661ba0c23ac973e958800656aadd3 else 0)))) else (if j < 722 then (if j < 720 then (if j = 504 then 0x70d07cb1cf9f43ab956aefd7f0064aaedbd else 0) else (if j < 721 then (if j = 720 then 0x8a3f183e1f6e7ff63878faa4f6cac34304b else 0) else (if j = 721 then 0x8a7ff855cd897e06746afca276c2c14705e else 0))) else (if j < 725 then (if j < 724 then (if j = 722 then 0x8bbe7861c87d3fb6408bffe296b2d047044 else 0) else (if j = 724 then 0x817eb8227a573ff67871f368c67ebb3e85a else 0)) else (if j < 726 then (if j = 725 then 0x80fff7728b63ff46e04cf3a75652db3d85e else 0) else (if j = 726 then 0x7b7ff75ad050ffe6d84ef5a8f6b2de30057 else 0))))) else (if j < 734 then (if j < 730 then (if j < 728 then (if j = 727 then 0x817ff72e776cfe270057f7a43686f13d060 else 0) else (if j < 729 then (if j = 728 then 0x7ebeb84a3b6e7eb7003cffe4463ec33fc72 else 0) else (if j = 729 then 0x7c7f07b6875d7fc70844ffe5667edf3585d else 0))) else (if j < 732 then (if j < 731 then (if j = 730 then 0x817e889a00767cc6bc75ffe17626e44486f else 0) else (if j = 731 then 0x7abca84ea251fbb73c68ffe1361f0537c88 else 0)) else (if j < 733 then (if j = 732 then 0x7ffcd7fe505b3ff6e07af5271632c94305f else 0) else (if j = 733 then 0x827d97ca2d66bff6f077fee3f63ee54244e else 0)))) else (if j < 737 then (if j < 735 then (if j = 734 then 0x797ee73ec250fff76042f827d5f2f83685c else 0) else (if j < 736 then (if j = 735 then 0x75fcb8326e587fa78836ffe60592d33e477 else 0) else (if j = 736 then 0x7a7c383e6859fd475867ffe2a5aef440c7a else 0))) else (if j < 739 then (if j < 738 then (if j = 737 then 0x6efe581ed846bff78016faea35c2d12f879 else 0) else (if j = 738 then 0x703e4776fd3fbff7ac2afd6885eaff2a069 else 0)) else (if j < 740 then (if j = 739 then 0x713e87dafd4f3d67a801faa6b5b6f330c8f else 0) else (if j = 740 then 0x70bd47b2fa3fbf17f01dffe6752b1732c76 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 329 then (if j < 282 then (if j < 277 then (if j < 274 then (if j < 273 then (if j = 272 then 0x803aa46deba746cffdfaf214557f0741d87 else 0) else (if j = 273 then 0x8033b4aa1f9dc49ffe00e216a546eb4a1aa else 0)) else (if j < 275 then (if j = 274 then 0x803ff4cdd1a5493f3a0df752c63f0a3917d else 0) else (if j < 276 then (if j = 275 then 0x803c642deda086bffe21f39395bf053b19b else 0) else (if j = 276 then 0x803764bde4a183bffe32edd55512fc439a7 else 0)))) else (if j < 279 then (if j < 278 then (if j = 277 then 0x803e2521f7a343effdfdf693e5bf1535d8e else 0) else (if j = 278 then 0x803ff421c6a28e6ed214f1d356beed36d8e else 0)) else (if j < 280 then (if j = 279 then 0x803ff4dd929d8aaee262fb523626ef38599 else 0) else (if j < 281 then (if j = 280 then 0x803e04ddb09d832ffe74ffd2454b0e371a4 else 0) else (if j = 281 then 0x803ff54da1a1109e25f9cc1786e6c0459c9 else 0))))) else (if j < 309 then (if j < 284 then (if j < 283 then (if j = 282 then 0x803ff509a0a1501dd628ef1356fedc3c186 else 0) else (if j = 283 then 0x803ff559cf98496ede30f592a682f635199 else 0)) else (if j < 291 then (if j = 284 then 0x803ff5316597ceae1a81fad2468ecc379a8 else 0) else (if j < 308 then (if j = 291 then 0x803ff5b59c9d8d4e4620f2d3f6aedf36197 else 0) else (if j = 308 then 0x80357431fc9d843ffe45e695b52aef451be else 0)))) else (if j < 312 then (if j < 310 then (if j = 309 then 0x803df465e299450ffe54f81295cf04345b1 else 0) else (if j < 311 then (if j = 310 then 0x803fc555b08fc68f1690ffd10616f3315b8 else 0) else (if j = 311 then 0x803f256df999c5effdedd7d675feea3d9db else 0))) else (if j < 313 then (if j = 312 then 0x803ff5397c97c82f0a93fd1225daea351b9 else 0) else (if j < 315 then (if j = 313 then 0x800235daa488ce5ffcefdca104f22374d4a else 0) else (if j = 315 then 0x800da5a2a8878ffffce2d4a085024270163 else 0)))))) else (if j < 472 then (if j < 449 then (if j < 375 then (if j < 330 then (if j = 329 then 0x800b35bec187954ffc69d7a13542486f537 else 0) else (if j = 330 then 0x8000153ac28e561fc46fd1a2e5964b7450a else 0)) else (if j < 378 then (if j = 375 then 0x803ed8173b625ec0074995b1a4f5d161e00 else 0) else (if j < 387 then (if j = 378 then 0x800017b6a160e818cd3daae5a6128a808eb else 0) else (if j = 387 then 0x80001702438912db71ddbd64073d827819d else 0)))) else (if j < 454 then (if j < 453 then (if j = 449 then 0x803c38133269970007b0862f1471e766a5f else 0) else (if j = 453 then 0x803ba80b13699ff007438caf2519cd6ae23 else 0)) else (if j < 455 then (if j = 454 then 0x803d982f406d119007e688b03431f861a55 else 0) else (if j < 471 then (if j = 455 then 0x803d17f74e6d0c30efff817023be0960685 else 0) else (if j = 471 then 0x8000164e5f82531b161bb4650745797bda8 else 0))))) else (if j < 592 then (if j < 475 then (if j < 474 then (if j = 472 then 0x800017362a8911ec11cfbf6356e9877a1a7 else 0) else (if j = 474 then 0x800016e23f8912fbc5d2bb24472d807a99e else 0)) else (if j < 476 then (if j = 475 then 0x800015ce6081d43b2a24b124873d6c7f5bf else 0) else (if j < 544 then (if j = 476 then 0x8000165e4c8453dad224a864b74d767f1d3 else 0) else (if j = 544 then 0x803ff93d30637426960fb3d527cb7d5252b else 0)))) else (if j < 749 then (if j < 658 then (if j = 592 then 0x80334569839cc81ddab8ffd0154a6c59ddd else 0) else (if j < 747 then (if j = 658 then 0x803ff5e5c7605a3f41cbdc8f2765ed8d1a1 else 0) else (if j = 747 then 0x800c5e1c01776386aab1c9a0d5465d6ad70 else 0))) else (if j < 750 then (if j = 749 then 0x80107ffc4e4da4d606aacbe1446a7063d9f else 0) else (if j < 751 then (if j = 750 then 0x8012effcc629a6c63a98caa103de8360dc6 else 0) else (if j = 751 then 0x80131ffd0c21e7260e76c9a033f690621bf else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 270 oHint uHint (270+k)) 512 1 := by
  decide +kernel


theorem checked : Rows 270 271 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row270

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
