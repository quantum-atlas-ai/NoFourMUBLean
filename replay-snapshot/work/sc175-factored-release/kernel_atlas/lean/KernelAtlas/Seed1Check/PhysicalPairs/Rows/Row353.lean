import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row353

private def oHint (j : Nat) : Nat := (if j < 584 then (if j < 417 then (if j < 406 then (if j < 404 then (if j = 403 then 0xc79952d6e04a7ff741664df2d6c719379f7 else 0) else (if j < 405 then (if j = 404 then 0xc95982f2cf4fbff70d6b4973e6bf0432e22 else 0) else (if j = 405 then 0xc69b52f6e850fff70d4b4fb436a3213a1d1 else 0))) else (if j < 407 then (if j = 406 then 0xc69b6356de543ff6bd4549b46693273c5db else 0) else (if j < 416 then (if j = 407 then 0xc91a32f2f54f7ff705474ab34667413edd1 else 0) else (if j = 416 then 0x3066daf540720eeffd54c395280103fa8b4 else 0)))) else (if j < 511 then (if j < 418 then (if j = 417 then 0x36261af96376cd4ffd36b814b8051cfc0ca else 0) else (if j < 419 then (if j = 418 then 0x3d24bb056d788d4e8d80ae56181507ffcdd else 0) else (if j = 419 then 0x38a53aed4c7a101f653cb45707c904ffccc else 0))) else (if j < 513 then (if j < 512 then (if j = 511 then 0x9c34a0fb59b5001c727002b5bb1478b269a else 0) else (if j = 512 then 0xa373322b2ba3401a232c0d774a348bb0e82 else 0)) else (if j < 518 then (if j = 513 then 0x89f4d06746bfcb2c81c800729c3488bbe54 else 0) else (if j = 518 then 0x9bf5a12f58ad859ade8d0077eb0c5cb8a84 else 0))))) else (if j < 591 then (if j < 587 then (if j < 585 then (if j = 584 then 0x96ab932ac6ab401d725f3aec19553791688 else 0) else (if j < 586 then (if j = 585 then 0x93b1d00734bdc34e8df516b04ae0b6a4aa6 else 0) else (if j = 586 then 0x9ab0725b14afc01c1a8719f16a44d0a8a84 else 0))) else (if j < 589 then (if j < 588 then (if j = 587 then 0x966b04e281a28019bf45356d89355eac1fe else 0) else (if j = 588 then 0xa1709322f6a14019cf401ab3c9d8c3ad273 else 0)) else (if j < 590 then (if j = 589 then 0x8d33500738c34c8e7d4b0fafaba8a4a3aad else 0) else (if j = 590 then 0x9375505756c647bd659d00734ba076b1aab else 0)))) else (if j < 594 then (if j < 592 then (if j = 591 then 0xa235a1375faf410b46ab00777ad059b2ab6 else 0) else (if j < 593 then (if j = 592 then 0x99b5901347bf857bd6610074bb305bb76b5 else 0) else (if j = 593 then 0xa9b1f3430f9d8018578c14f5b98ca4abea5 else 0))) else (if j < 597 then (if j < 596 then (if j = 594 then 0x8c33e00732b8cc0ba63907330b987ac224f else 0) else (if j = 596 then 0x8db5608b46c04c3c59b40073abf070b7e7d else 0)) else (if j < 714 then (if j = 597 then 0x8cb4f0073eb50edab24b04b4fb984ec6256 else 0) else (if j = 714 then 0x7696de266d0064d8f58e582a588516d9d63 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 490 then (if j < 466 then (if j < 387 then (if j < 385 then (if j = 384 then 0x8004484e2b433463c66c496aa5f7aec0001 else 0) else (if j < 386 then (if j = 385 then 0x8000988e4247b2d38e5a4a2b55d3a2c1c01 else 0) else (if j = 386 then 0x8002c7ba4a4770c4826d492b360b9ac1c01 else 0))) else (if j < 397 then (if j < 388 then (if j = 387 then 0x800018365654ae7436444deb85e385bf012 else 0) else (if j = 388 then 0x800327e6254befd51a604b2a962795c1401 else 0)) else (if j < 425 then (if j = 397 then 0x8005a9768657af46f5137c67c5e636f8c01 else 0) else (if j = 425 then 0x80336cd21649a048797eb0a0a6b2d3aa801 else 0)))) else (if j < 471 then (if j < 468 then (if j < 467 then (if j = 466 then 0x8001d7ca4b4fb2433a80472b35dba0c5001 else 0) else (if j = 467 then 0x800257ba265030646a7b486a961396c5401 else 0)) else (if j < 470 then (if j = 468 then 0x800127de2c592fa416694b2ac5f797c3801 else 0) else (if j = 470 then 0x8001074a554fae64768846eb560f89c6c01 else 0))) else (if j < 475 then (if j < 473 then (if j = 471 then 0x8000173e695bac843a724aabc5f379c3c0f else 0) else (if j = 473 then 0x8003d70635526f94ca8648aa862799c3801 else 0)) else (if j < 488 then (if j = 475 then 0x8001d66e515cac85028c48aaf62f82c6401 else 0) else (if j = 488 then 0x8035f697e0689794e628547b06a62ec8c01 else 0))))) else (if j < 501 then (if j < 493 then (if j < 491 then (if j = 490 then 0x80358617d8711645c20e54fb36aa33c5c01 else 0) else (if j < 492 then (if j = 491 then 0x8035470bd1655a84b206553b26a61dcbc01 else 0) else (if j = 492 then 0x803517abdd5c57e4922952fa76da0dd1801 else 0))) else (if j < 496 then (if j < 495 then (if j = 493 then 0x803526ffdf6195759223537a76e619cd001 else 0) else (if j = 495 then 0x8033e603c7751914ca2458f936ae35c9401 else 0)) else (if j < 497 then (if j = 496 then 0x8033c61bcc77951526395738e6c239ca401 else 0) else (if j = 497 then 0x803486c3d96558d4ba29573946da21cd401 else 0)))) else (if j < 665 then (if j < 619 then (if j < 502 then (if j = 501 then 0x8033c65bc66cd7f5921157f936e624cb401 else 0) else (if j = 502 then 0x8032971fbc6a1685122c56f7e70a18d2401 else 0)) else (if j < 623 then (if j = 619 then 0x8000192a7b552e643dfa6ceb75c20da5184 else 0) else (if j = 623 then 0x800018523d4e32b4c62265aaf5f1f1b3582 else 0))) else (if j < 671 then (if j < 667 then (if j = 665 then 0x8003a9961d5f6f6934b973e155d767cec01 else 0) else (if j = 667 then 0x8003d99e624b31d84cd8762165cf67cd401 else 0)) else (if j < 758 then (if j = 671 then 0x800018ce1e50b9f721048b9b9553788e116 else 0) else (if j = 758 then 0x800015662193dfdbad5135a349aa91fac0c else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 353 oHint uHint (353+k)) 416 14 := by
  decide +kernel


theorem checked : Rows 353 354 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row353

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
