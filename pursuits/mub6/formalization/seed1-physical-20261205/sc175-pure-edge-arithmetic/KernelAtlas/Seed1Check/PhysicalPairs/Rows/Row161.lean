import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row161

private def oHint (j : Nat) : Nat := (if j < 328 then (if j < 205 then (if j < 198 then (if j < 197 then (if j = 196 then 0x4d9e1af4956b1fab1261a11f6ae23ea4401 else 0) else (if j = 197 then 0x4ede2a34856be2cad2799fe05aaa3da5401 else 0)) else (if j < 200 then (if j = 198 then 0x4f1c4ac0a56c221a3a699c9f7afe4ea3401 else 0) else (if j < 201 then (if j = 200 then 0x50dcca0c646be47aca8c9d606aaa48a4401 else 0) else (if j = 201 then 0x515b5ae49d67632a1276989ecb1a61a2c01 else 0)))) else (if j < 321 then (if j < 206 then (if j = 205 then 0x4edc4b149267a02afa699f5f0afe4ba2c01 else 0) else (if j < 320 then (if j = 206 then 0x501c6a7c7372e26ad6629ea00ada46a2c01 else 0) else (if j = 320 then 0x90f3f86f7329e5e59e1048f4d2de4fffc7a else 0))) else (if j < 325 then (if j = 321 then 0x88f2693357292554aa424cb3831e4affc73 else 0) else (if j < 326 then (if j = 325 then 0x94f557e38428a2a63e3841f3226a62ffcbb else 0) else (if j = 326 then 0x9173a82f872de2756a444631c2566cffcba else 0))))) else (if j < 767 then (if j < 416 then (if j < 331 then (if j = 328 then 0x8c73575f654058f7a6594bb1b29a3bffccb else 0) else (if j = 331 then 0x8cb347df6c325eb6d24246b0729e57ffcd2 else 0)) else (if j < 417 then (if j = 416 then 0x94b53747992bdff6925345b0b21277ffcd4 else 0) else (if j < 766 then (if j = 417 then 0x953596b3913a5a17427847f1a1ea59ffce9 else 0) else (if j = 766 then 0xaee93172796c68891ab56b63bd069d0063e else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0xafa93152746ca8495eb26ba57cda9900630 else 0) else (if j < 779 then (if j = 778 then 0xacaa911e7d76a8f90a996b22fd4eb600620 else 0) else (if j = 779 then 0xafe9315a776ce768fad66be63cd6830063a else 0))) else (if j < 781 then (if j = 780 then 0xacea50c6747b68c91ea36be4ed3aa900612 else 0) else (if j < 782 then (if j = 781 then 0xad69f1c67f6f67c9069e68a49d329f0062e else 0) else (if j = 782 then 0xaea97186737266f92ab36a26ed028e00621 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 458 then (if j < 303 then (if j < 294 then (if j < 276 then (if j < 274 then (if j < 273 then (if j = 272 then 0x800245094da68a58afff8890289e6635b85 else 0) else (if j = 273 then 0x8004f5517da544e91bff8911b8825e3d35d else 0)) else (if j < 275 then (if j = 274 then 0x800016a56b955726039d8a9068b66534373 else 0) else (if j = 275 then 0x800015d95d9c53468fdd8a8f98ba6d2f78d else 0))) else (if j < 279 then (if j < 278 then (if j = 276 then 0x800015a942a54e67ebd88b5078d66831776 else 0) else (if j = 278 then 0x800016414c929b75cbaa89cfd8b2712e78b else 0)) else (if j < 282 then (if j = 279 then 0x800016c56c9720153f328a1158e66735750 else 0) else (if j < 293 then (if j = 282 then 0x800017056a905f9503558a10f8ba6935b5e else 0) else (if j = 293 then 0x80001a6e3792a3f3eda9a5a5b70e4859d99 else 0))))) else (if j < 298 then (if j < 296 then (if j < 295 then (if j = 294 then 0x80001af66898aa91d957a9a6f6ce4255998 else 0) else (if j = 295 then 0x80001a964e9a706270fcaae5d67648545b8 else 0)) else (if j < 297 then (if j = 296 then 0x80001a8a76a334510cccaaa7163e47545b1 else 0) else (if j = 297 then 0x80001a6288a5b1523c9fa8e6d6c642525a9 else 0))) else (if j < 300 then (if j < 299 then (if j = 298 then 0x80001a025f9de883c92ca466071647571a3 else 0) else (if j = 299 then 0x80001a466b95e0246d90a426e7524758186 else 0)) else (if j < 301 then (if j = 300 then 0x8000197a439a1556a5fc9ea607a64f5e17a else 0) else (if j < 302 then (if j = 301 then 0x80001a225794a9830174a3e696ba485ada0 else 0) else (if j = 302 then 0x80001a46508d9c94c5f0a226974e4a5cd7e else 0)))))) else (if j < 336 then (if j < 308 then (if j < 305 then (if j < 304 then (if j = 303 then 0x80001a9e568967e3518aa6e6b6be485899a else 0) else (if j = 304 then 0x80001a7293972c32f8efa827e6ca4453995 else 0)) else (if j < 306 then (if j = 305 then 0x8000196255945f6575af9ea6674a4d5cd8f else 0) else (if j = 306 then 0x800018aa3fa285f99e4e99a6080e5a62960 else 0))) else (if j < 333 then (if j < 332 then (if j = 308 then 0x800015294fa6ce279bfd8b8f98c2712db8d else 0) else (if j = 332 then 0x80001a66729227d4411ca7e6b7064654599 else 0)) else (if j < 334 then (if j = 333 then 0x800019924e971e962d7fa0e5b7724c59594 else 0) else (if j < 335 then (if j = 334 then 0x80001996628e67252542a22646f24b599a1 else 0) else (if j = 335 then 0x800019d2609215f6d5d1a06687aa4e5a978 else 0))))) else (if j < 399 then (if j < 378 then (if j < 337 then (if j = 336 then 0x800018fe569d11d825d49ca627e2535a97f else 0) else (if j = 337 then 0x800019ca8696a3a5611aa027874e3f5918f else 0)) else (if j < 398 then (if j = 378 then 0x800019013d92a9d56a418fd409a6bc60ddd else 0) else (if j = 398 then 0x800019d2c96466163938a795764a6a40f0e else 0))) else (if j < 401 then (if j < 400 then (if j = 399 then 0x80001a0f274d6985e504aa9516326c3b722 else 0) else (if j = 400 then 0x8000193b474b2e951d06a81416627e38b28 else 0)) else (if j < 402 then (if j = 401 then 0x80001a3f42382b36a4e9ab95a6166a38f27 else 0) else (if j < 415 then (if j = 402 then 0x800018bedd6029761150a4d516866b3e716 else 0) else (if j = 415 then 0x803ffc655e8c5f456215ce9f063a1674161 else 0))))))) else (if j < 494 then (if j < 482 then (if j < 465 then (if j < 463 then (if j < 462 then (if j = 458 then 0x80001a5d8749e6b77a74a313c58a448be67 else 0) else (if j = 462 then 0x80001955c049e346bae3a093957a299127b else 0)) else (if j < 464 then (if j = 463 then 0x800018adc15e5e96faf59e55255e0f96276 else 0) else (if j = 464 then 0x8000191da25124378eae9f1415aa308d277 else 0))) else (if j < 478 then (if j < 477 then (if j = 465 then 0x800018dd9d5521672af9a053b5621c90690 else 0) else (if j = 477 then 0x80001aaeb0546417014aa95636366540309 else 0)) else (if j < 479 then (if j = 478 then 0x800019a6d853e9a59568a614b68e763c715 else 0) else (if j < 480 then (if j = 479 then 0x800019c2a55ea3d78549a696e6425a43b02 else 0) else (if j = 480 then 0x8000198adb55a9d6d514a755763a6f3e716 else 0))))) else (if j < 489 then (if j < 487 then (if j < 483 then (if j = 482 then 0x800019e270596686c593a355e6966d41afe else 0) else (if j = 483 then 0x8000198ae64129f69967a615a68a6a3b317 else 0)) else (if j < 488 then (if j = 487 then 0x803ff789f3f65dd7b892a59842be7257f6b else 0) else (if j = 488 then 0x803ff7ee43de60f6f489a616133a854bb8c else 0))) else (if j < 491 then (if j < 490 then (if j = 489 then 0x803ff881e0df5e188c8aa51802f26552b87 else 0) else (if j = 490 then 0x803ff77dcce8e288986fab567302764fb7e else 0)) else (if j < 492 then (if j = 491 then 0x803ff72a26d3e417d494a017530a6358f87 else 0) else (if j < 493 then (if j = 492 then 0x803ff8163bc420c6f4efa196e34a7650b86 else 0) else (if j = 493 then 0x803ff815f6cb62280cbeab95735a824778b else 0)))))) else (if j < 508 then (if j < 498 then (if j < 496 then (if j < 495 then (if j = 494 then 0x803ff6e9dbd96177ad0ba29852d2675eb5e else 0) else (if j = 495 then 0x803ff61e08e164773cdea556d2fa7a59f63 else 0)) else (if j < 497 then (if j = 496 then 0x803ff70ddbe8607720fcab96c2ee8b52b5b else 0) else (if j = 497 then 0x803ff6fa4fc365e6a0e8a5d4d37a8a4cb84 else 0))) else (if j < 500 then (if j < 499 then (if j = 498 then 0x803ff77199cc646958c6a71733125c5737a else 0) else (if j = 499 then 0x803ff73974df6178f8f7ab9782ea6f56b5b else 0)) else (if j < 501 then (if j = 500 then 0x803ff5c9f4c9e7c7ad11a157130a6361763 else 0) else (if j < 502 then (if j = 501 then 0x803ff659d2cda76860dcab5533427c51374 else 0) else (if j = 502 then 0x803ff6e9d6c524377144a8964342805475b else 0))))) else (if j < 548 then (if j < 532 then (if j < 509 then (if j = 508 then 0x8000195da4552077c6bba01465822292a6e else 0) else (if j = 509 then 0x800019957249640816c1a212f58a2f8ca87 else 0)) else (if j < 547 then (if j = 532 then 0x8000145e54a5ab18c91a5d23b9e68d8a526 else 0) else (if j = 547 then 0x800016adf4a0e877d16063a319ce6e89d3b else 0))) else (if j < 550 then (if j < 549 then (if j = 548 then 0x8000185162a327b6f1c56c2229b26289d39 else 0) else (if j = 549 then 0x80001599c2b2eb18095662235a0e798dd13 else 0)) else (if j < 551 then (if j = 550 then 0x80001585fca466e8d56d62e329ea738c129 else 0) else (if j < 553 then (if j = 551 then 0x80001775f49e23d86561642329d6598d13d else 0) else (if j = 553 then 0x8000194d4ba062f78dcd6b6259c64c8cd3d else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 161 oHint uHint (161+k)) 608 14 := by
  decide +kernel


theorem checked : Rows 161 162 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row161

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
