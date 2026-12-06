import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row332

private def oHint (j : Nat) : Nat := (if j < 471 then (if j < 421 then (if j < 387 then (if j < 385 then (if j = 384 then 0x3b77135c0193e0dfbaed63c70fe941892b1 else 0) else (if j < 386 then (if j = 385 then 0x3af6e3bc14955fcfa2d45d060ffd5788ac2 else 0) else (if j = 386 then 0x34b5a2c04f8b5f2ffef469c47fc1478a2c1 else 0))) else (if j < 388 then (if j = 387 then 0x3635d38841919eefa6d065053ffd428beb7 else 0) else (if j < 420 then (if j = 388 then 0x3576f358018e620f8efc6746af9d34862d5 else 0) else (if j = 420 then 0x7af1c95f153958c716539be683d8c05dbff else 0)))) else (if j < 468 then (if j < 466 then (if j = 421 then 0x7ef178ef2339d5473a909167e41cce5b3ff else 0) else (if j < 467 then (if j = 466 then 0x367343404996de2f8ad96745effd73802a0 else 0) else (if j = 467 then 0x3275533c0195615f6afd63860fe95b79ee4 else 0))) else (if j < 469 then (if j = 468 then 0x3634d3cc0198e15ee6ea65880ff5427eec1 else 0) else (if j < 470 then (if j = 469 then 0x333453a033969f8f1add6245bffd5c7ded9 else 0) else (if j = 470 then 0x2d336280628d5e2ffefc6982dff9727d6d7 else 0))))) else (if j < 582 then (if j < 474 then (if j < 472 then (if j = 471 then 0x2eb1f2bc848f5d5fc6de6e037ffd6882eae else 0) else (if j < 473 then (if j = 472 then 0x2cb75344018fa22f470e63c4fff91f80715 else 0) else (if j = 473 then 0x2e3472602791a09fcf116f455ffd3e7e2c8 else 0))) else (if j < 475 then (if j = 474 then 0x2d74231849919fff06fc6c856ffd2381ee0 else 0) else (if j < 476 then (if j = 475 then 0x297231dc6f8d9f7f931c72c3affd3d7cedb else 0) else (if j = 476 then 0x2cf262d43c98202ec70e69c5cffd4b74af0 else 0)))) else (if j < 659 then (if j < 653 then (if j = 582 then 0x6e44ae710564001f95dae910a5e444f51ce else 0) else (if j < 657 then (if j = 653 then 0x7d476ded3366001f25e3d3d3760060fadbb else 0) else (if j = 657 then 0x8a491dad4c6d803f81a5ca95d53859ffddd else 0))) else (if j < 663 then (if j < 661 then (if j = 659 then 0x80b990c8df97e04b77ba27d89ffd769cdec else 0) else (if j = 661 then 0x7c7a903ce699a06b4fd52a589ffd4897e25 else 0)) else (if j < 669 then (if j = 663 then 0x873b50dcd38f625c0f9a23d8effd4eaf9d6 else 0) else (if j = 669 then 0x7dfad06cfe9561bb73a42ad91ffd3ca1204 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 541 then (if j < 427 then (if j < 362 then (if j < 360 then (if j < 345 then (if j = 342 then 0x803ff76a6949a0bc556aa5d6e7851d7cf0e else 0) else (if j = 345 then 0x803ff692f15e9c8c0519a6d766c5347bf1a else 0)) else (if j < 361 then (if j = 360 then 0x80001602bf95d3ba8d847426c97147a717f else 0) else (if j = 361 then 0x800016ea8293935a29b171e619654fa8d8a else 0))) else (if j < 366 then (if j < 363 then (if j = 362 then 0x8000160a7e9b173a55857565f98539aa586 else 0) else (if j = 363 then 0x800014eab699574ae5757766997938aa176 else 0)) else (if j < 368 then (if j = 366 then 0x8000165e9691955ae17776a5d9693bac97d else 0) else (if j = 368 then 0x800015a28493d65a7db97466695949aa97c else 0)))) else (if j < 537 then (if j < 438 then (if j < 434 then (if j = 427 then 0x803ccffd027c196745abfc99b5325e42dbd else 0) else (if j = 434 then 0x803cdffccb7e983791d7f9da356263401bd else 0)) else (if j < 536 then (if j = 438 then 0x803deffc67a35387160cfd99e51a9a371b5 else 0) else (if j = 536 then 0x800016565bb692c839fb9edab964eb726cf else 0))) else (if j < 539 then (if j < 538 then (if j = 537 then 0x803ffbb6175a12f4fb2956eda7d543c5980 else 0) else (if j = 538 then 0x803ffa5de84e1b550b535b6d481521ca973 else 0)) else (if j < 540 then (if j = 539 then 0x803ffac9aa6adab48f2d5eedc7a912c898e else 0) else (if j = 540 then 0x803ffb320d63d9342afe5c6be77d2dcd992 else 0))))) else (if j < 632 then (if j < 557 then (if j < 554 then (if j < 542 then (if j = 541 then 0x803ff9a9785d1d95af6760ae181913c8d66 else 0) else (if j = 542 then 0x803ff93dd95fe0c4932a5fec17f0fcce593 else 0)) else (if j < 556 then (if j = 554 then 0x803ffa4a484cd7459b1a55ac883140c6180 else 0) else (if j = 556 then 0x803ff875ef4ba035c7525c6ce88105c897f else 0))) else (if j < 630 then (if j < 559 then (if j = 557 then 0x803ff9fe064f1af5bb235d2b47e147cf95e else 0) else (if j = 559 then 0x803ff809e253a156372b612af82921cf56a else 0)) else (if j < 631 then (if j = 630 then 0x80001701e764f0059a635e63c5dadd925ae else 0) else (if j = 631 then 0x80001891d63e75a7a1cf5d63f5e6e49519b else 0)))) else (if j < 761 then (if j < 754 then (if j < 753 then (if j = 632 then 0x800014b1f8732a57f66d5d24160af58f596 else 0) else (if j = 753 then 0x8000155a1a8ae4cd08da611d38fa2bc3534 else 0)) else (if j < 760 then (if j = 754 then 0x80001452398822cd6112631d98f621c492b else 0) else (if j = 760 then 0x8000147e3678e47eb4d85edc78ea1ed0925 else 0))) else (if j < 778 then (if j < 762 then (if j = 761 then 0x800015764489226d28ce619e38ea21c093c else 0) else (if j = 762 then 0x80001492487ca10e78f85d5ce8fa01cf941 else 0)) else (if j < 780 then (if j = 778 then 0x800017d54877a0c5ff5c705879922fab175 else 0) else (if j < 782 then (if j = 780 then 0x80001799578762257b28711869a635a597d else 0) else (if j = 782 then 0x8000187150915fd5cede741869de3c9c584 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 0 16 := by
  exact cached_segment 332 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 16 16 := by
  exact cached_segment 332 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 32 16 := by
  exact cached_segment 332 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 48 16 := by
  exact cached_segment 332 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 64 16 := by
  exact cached_segment 332 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 80 16 := by
  exact cached_segment 332 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 96 16 := by
  exact cached_segment 332 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 112 16 := by
  exact cached_segment 332 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 128 16 := by
  exact cached_segment 332 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 144 16 := by
  exact cached_segment 332 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 160 16 := by
  exact cached_segment 332 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 176 16 := by
  exact cached_segment 332 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 192 16 := by
  exact cached_segment 332 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 208 16 := by
  exact cached_segment 332 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 224 16 := by
  exact cached_segment 332 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 240 16 := by
  exact cached_segment 332 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 256 16 := by
  exact cached_segment 332 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 272 16 := by
  exact cached_segment 332 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 288 16 := by
  exact cached_segment 332 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 304 16 := by
  exact cached_segment 332 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 320 16 := by
  exact cached_segment 332 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 336 16 := by
  exact cached_segment 332 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 352 16 := by
  exact cached_segment 332 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 368 16 := by
  exact cached_segment 332 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 384 16 := by
  exact cached_segment 332 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 400 16 := by
  exact cached_segment 332 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 416 16 := by
  exact cached_segment 332 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 432 16 := by
  exact cached_segment 332 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 332 oHint uHint (332+k)) 448 3 := by
  exact cached_segment 332 oHint uHint 448 3 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 332 333 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row332

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
