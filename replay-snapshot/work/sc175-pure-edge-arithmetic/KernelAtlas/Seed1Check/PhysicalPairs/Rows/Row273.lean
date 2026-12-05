import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row273

private def oHint (j : Nat) : Nat := (if j < 589 then (if j < 517 then (if j < 513 then (if j < 511 then (if j = 336 then 0x3364110b0ca8401d12d3127909f4ddc51ba else 0) else (if j < 512 then (if j = 511 then 0xb2ab0aa9a471918ffccfa999377c38fc5c1 else 0) else (if j = 512 then 0xadea9ac1a671915ef50c9fda27b80cffde7 else 0))) else (if j < 515 then (if j < 514 then (if j = 513 then 0xb6abbac59a6c145fe0c4b0d8e77046ffd91 else 0) else (if j = 514 then 0xba6cfafd826915fffcb9bb9847386bf8d75 else 0)) else (if j < 516 then (if j = 515 then 0xb8aceadd856993fffcdbbed8674854f2d91 else 0) else (if j = 516 then 0xb26baabd9968947ef110ac5a578c25ffda5 else 0)))) else (if j < 585 then (if j < 519 then (if j < 518 then (if j = 517 then 0xb72c9ae9886dd40ffcc2ba19d71422fb9a9 else 0) else (if j = 518 then 0xb5ecbb018d6dd24ffcd3b35987340cfe5cb else 0)) else (if j < 584 then (if j = 519 then 0xba2d9add6e6795dffcddc8d8172089e7570 else 0) else (if j = 584 then 0xa3a83965bc82517ffcc6959a47f080e71f3 else 0))) else (if j < 587 then (if j < 586 then (if j = 585 then 0xac69c9f9b673d62f84b69b9a47c844ffdbd else 0) else (if j = 586 then 0xada9ea55aa78113fc0d6a05a57a42affdcb else 0)) else (if j < 588 then (if j = 587 then 0xa327e9a9aa878a5ffd22939b37cc72eb9ef else 0) else (if j = 588 then 0xa8a97a69a67790dec11f97db27dc12ffde9 else 0))))) else (if j < 596 then (if j < 592 then (if j < 590 then (if j = 589 then 0xb12a9a7da57218af9082a459e77050ffdaa else 0) else (if j < 591 then (if j = 590 then 0xb12afa91977496df9c9aa9daf73434ffdae else 0) else (if j = 591 then 0xafab1ab59673935f50dfa79ad76012ffdce else 0))) else (if j < 594 then (if j < 593 then (if j = 592 then 0xae6a1aada670197e3cc39f9bd72c59ffda6 else 0) else (if j = 593 then 0xaa6a0aad9f7c131eecd49a1ac7941bffdef else 0)) else (if j < 595 then (if j = 594 then 0xaeeaaa75a26997ee5d02a39bb77052ffd8e else 0) else (if j = 595 then 0xb3ab6abd8e6e58ef34aaae5b17184dffd88 else 0)))) else (if j < 644 then (if j < 598 then (if j < 597 then (if j = 596 then 0xb5ec2ac98d6f15dffca4b459c7084ff85a3 else 0) else (if j = 597 then 0xb2ecaab98968175ef8f3ae9b57303affd8f else 0)) else (if j < 643 then (if j = 598 then 0xb96ddaf5726117cf6cf3bc5a073859ffd4c else 0) else (if j = 643 then 0x49d2938101bed227cbff439a5da9be51af2 else 0))) else (if j < 708 then (if j < 707 then (if j = 644 then 0x4ad213d505bc51c7a7ff3d9a1d85c052f10 else 0) else (if j = 707 then 0x4bd1e2bd21c792976bff4717cde1655ab34 else 0)) else (if j < 709 then (if j = 708 then 0x4e5032f125bb1397a7ff40993dc9ec546d0 else 0) else (if j = 709 then 0x4e90426d0cc394d7bfff46d8eda59b5baf8 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 533 then (if j < 470 then (if j < 387 then (if j < 384 then (if j < 378 then (if j = 345 then 0x800a96ee6e9b5949cd5556e6e9fc01fa5cd else 0) else (if j = 378 then 0x803196ba376b2369d1bf6b1be97401c2729 else 0)) else (if j < 385 then (if j = 384 then 0x800be641e97a5b1b7a0646a678b401e4abf else 0) else (if j < 386 then (if j = 385 then 0x800a16ba087f17bb220143a6c8dc01e2ac3 else 0) else (if j = 386 then 0x800c56220879d9eb82014566d8b001e52bc else 0)))) else (if j < 467 then (if j < 388 then (if j = 387 then 0x800ad68a1e86572b41da436728f001e36b7 else 0) else (if j < 466 then (if j = 388 then 0x800d163dd5795acc1dfa452678a001e92b8 else 0) else (if j = 466 then 0x8009c65a1c8058ba9a114526e8dc01e0ac4 else 0))) else (if j < 468 then (if j = 467 then 0x800b666de679d97b821743e688ac01e6ac1 else 0) else (if j < 469 then (if j = 468 then 0x800af665f183994b59f34466a8dc01e56b7 else 0) else (if j = 469 then 0x8009a6b61d86d56b05f941a728f801e2ebe else 0))))) else (if j < 475 then (if j < 472 then (if j < 471 then (if j = 470 then 0x800b264a1e7ad7ab1a1b436708b801e42c3 else 0) else (if j = 471 then 0x800a863a3a87967ad5f3436798f001e1eb8 else 0)) else (if j < 473 then (if j = 472 then 0x800c3699ed80d7abfde741e6c8c401e9ab3 else 0) else (if j < 474 then (if j = 473 then 0x800c95b5ef79dbbbb20c4626989c01e7eb7 else 0) else (if j = 474 then 0x800ba64e1c8a174b69d0432738f001e66ab else 0)))) else (if j < 507 then (if j < 476 then (if j = 475 then 0x800c55ae1b8019bb3e05456718b801e66b2 else 0) else (if j < 477 then (if j = 476 then 0x8009d61a0c83d79b2e1142a708cc01e5ebb else 0) else (if j = 477 then 0x80397ef93c75d78865a1ccd917840189b29 else 0))) else (if j < 531 then (if j = 507 then 0x803c75b3ff329935f6ae702f47c4e645b62 else 0) else (if j < 532 then (if j = 531 then 0x803ff16220fee9083cef72581eb2462522f else 0) else (if j = 532 then 0x803fc2fd6cffec06d95e6f18ce9a1c2ea34 else 0)))))) else (if j < 614 then (if j < 549 then (if j < 544 then (if j < 535 then (if j = 533 then 0x803f5159b2ffe9b85d4874589e824c21232 else 0) else (if j = 535 then 0x803ff431a7fe2626795666584f29d83ee41 else 0)) else (if j < 546 then (if j = 544 then 0x803f533915ffee28053a7998ddf6a410e20 else 0) else (if j < 548 then (if j = 546 then 0x803ff4954dfdeaa75d1668991eda0030251 else 0) else (if j = 548 then 0x803ff7985bfb29943e286199ded9a54be43 else 0)))) else (if j < 609 then (if j < 550 then (if j = 549 then 0x803f4488e7ffeb8609bb6b199e75ef3d62e else 0) else (if j < 608 then (if j = 550 then 0x803f941d17ffe7e6e1ac6a18fee5f635e3b else 0) else (if j = 608 then 0x800016ae134f3575a64d582856021ca31f4 else 0))) else (if j < 610 then (if j = 609 then 0x80001815d63fb7465a2659a7e6161ca15f6 else 0) else (if j < 611 then (if j = 610 then 0x8000170e5b61edd4d24f5ba8a62dc1a7622 else 0) else (if j = 611 then 0x800017b6374fef55d6395b287649cfa5619 else 0))))) else (if j < 744 then (if j < 616 then (if j < 615 then (if j = 614 then 0x800018867269e555921262a8768d69a724c else 0) else (if j = 615 then 0x800018b67b622ba4360f5fa8f64186a8643 else 0)) else (if j < 617 then (if j = 616 then 0x800018322853731581f45ba88621e2a5210 else 0) else (if j < 632 then (if j = 617 then 0x800017f9fe4738a4c23366a6f576c6841c7 else 0) else (if j = 632 then 0x800594d645c2401a4ae9666d49d833f4d18 else 0)))) else (if j < 767 then (if j < 758 then (if j = 744 then 0x800018ecf27e62039bcc4c9c2a6d33ea5a6 else 0) else (if j < 766 then (if j = 758 then 0x800018b0fa86200467a24ddcba7133ea597 else 0) else (if j = 766 then 0x800165022f7aa1adb9213ce3b98d85ffce8 else 0))) else (if j < 779 then (if j = 767 then 0x800015761182a3acf1143ce349a585f7909 else 0) else (if j < 782 then (if j = 779 then 0x8000f5123f84209df0ec3923f9b587ffce6 else 0) else (if j = 782 then 0x80001641ee94641bb505406329cd94e7d26 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 273 oHint uHint (273+k)) 496 14 := by
  decide +kernel


theorem checked : Rows 273 274 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row273

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
