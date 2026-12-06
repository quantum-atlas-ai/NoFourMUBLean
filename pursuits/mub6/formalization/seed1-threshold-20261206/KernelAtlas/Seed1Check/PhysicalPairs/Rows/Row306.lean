import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row306

private def oHint (j : Nat) : Nat := (if j < 581 then (if j < 469 then (if j < 388 then (if j < 385 then (if j < 384 then (if j = 308 then 0xc725a00758a48a3cf23619f2ca9c45cb25c else 0) else (if j = 384 then 0x3f7143c461a7d97ffe856bc79f1cb7a1ae4 else 0)) else (if j < 386 then (if j = 385 then 0x3e30645873a8d6fffe726886df20f59cacf else 0) else (if j < 387 then (if j = 386 then 0x3baf5380aaa0582ffe8272061ecce39e6d6 else 0) else (if j = 387 then 0x3baeb4409aa5576ffe5a6e867f010e9d2a9 else 0)))) else (if j < 466 then (if j < 420 then (if j = 388 then 0x3b70e3d059a3da6ffe8b6f073ed8c89c6f2 else 0) else (if j < 421 then (if j = 420 then 0x722d39d2913c208805f6a16315b80180fda else 0) else (if j = 421 then 0x75edb97aaf375df7fa2e9864d5bc017c3f5 else 0))) else (if j < 467 then (if j = 466 then 0x37ee13cc95a9965ffe7d70c5df50f795acc else 0) else (if j < 468 then (if j = 467 then 0x36ef83e454a858affe976e063f28d89230a else 0) else (if j = 468 then 0x376f642444ac195ffe7c6dc6ff74e094ada else 0))))) else (if j < 475 then (if j < 472 then (if j < 470 then (if j = 469 then 0x362da4707ca8d69ffe6b6e05cf411b912ca else 0) else (if j < 471 then (if j = 470 then 0x352ce3a0b8a0963ffe8c7504aee50e91ae3 else 0) else (if j = 471 then 0x356b73d0cea1d66ffe627784eef531936a6 else 0))) else (if j < 473 then (if j = 472 then 0x346f543c59a4d96ffe7e6ec5af14f394af0 else 0) else (if j < 474 then (if j = 473 then 0x366ea30883a459fffe9a76466f04c0966f7 else 0) else (if j = 474 then 0x32acd4148aa5589ffe6374c54f450a946ba else 0)))) else (if j < 577 then (if j < 476 then (if j = 475 then 0x30ac12e8b4a118bffe937a445f20ec922e4 else 0) else (if j < 575 then (if j = 476 then 0x2ded13846baad7effe9c73444fa4e98af02 else 0) else (if j = 575 then 0x6a093c395b588d9f597cd29636a401f09ed else 0))) else (if j < 578 then (if j = 577 then 0x728aec1d76570e8ee57cc69766d001fa9d8 else 0) else (if j < 580 then (if j = 578 then 0x74091c1582574b6ffd5ed017664041f45ad else 0) else (if j = 580 then 0x788a6c099053cc7f5d76c557d6c02cffd99 else 0)))))) else (if j < 654 then (if j < 648 then (if j < 583 then (if j < 582 then (if j = 581 then 0x764b9c4587614c5ec962bf97368c01fbe03 else 0) else (if j = 582 then 0x7dcacbd9a15b0bdffd39c99916004df859e else 0)) else (if j < 646 then (if j = 583 then 0x7ccb1c299f5d894f9160bf17d66833ffdc2 else 0) else (if j < 647 then (if j = 646 then 0x7bc9ec056d5b0faf594dc759a60801fc9d9 else 0) else (if j = 647 then 0x748e8bc5766292bd1196b1d7e75c01f3a1d else 0)))) else (if j < 651 then (if j < 649 then (if j = 648 then 0x7acccbed8b5b8f4df990b458371c11ffddc else 0) else (if j < 650 then (if j = 649 then 0x7c4e2bf992654ecda57cad57f70c01ff213 else 0) else (if j = 650 then 0x82cc0bc58d5d4f9ee951bbda464020ffdc2 else 0))) else (if j < 652 then (if j = 651 then 0x85ca1bdd995acd7ffd26c4da95a44cfe999 else 0) else (if j < 653 then (if j = 652 then 0x81899bcd8d540edfa952c5d9f63c4dffd73 else 0) else (if j = 653 then 0x860cab9db25d4c7f5d4bb959f65c56ffd94 else 0))))) else (if j < 662 then (if j < 657 then (if j < 655 then (if j = 654 then 0x858c2bed9d62cd0f0545b659f60835ffdd7 else 0) else (if j < 656 then (if j = 655 then 0x850e3bc1af654a1ec971ac9946a03effddb else 0) else (if j = 656 then 0x8b0deb75b7618c4f2551adda766c69ffda3 else 0))) else (if j < 659 then (if j = 657 then 0x8dce9b69bc680aff9d2cae9b161459ffdbc else 0) else (if j < 661 then (if j = 659 then 0x7236e18917a6db490bff32d96e8a0b67e50 else 0) else (if j = 661 then 0x7076b16d19a91c08cbff37193e51c96b286 else 0)))) else (if j < 666 then (if j < 663 then (if j = 662 then 0x7135c26524a25a687fff2eda7e7a156265f else 0) else (if j < 664 then (if j = 663 then 0x737831611ea19ce907ff2c19aeae246ba36 else 0) else (if j = 664 then 0x713572711ca599988bff3359ae2de86628d else 0))) else (if j < 668 then (if j = 666 then 0x6d75a1e543a799b857ff32d84e720f64e71 else 0) else (if j < 669 then (if j = 668 then 0x69f611113eafda688fff39572eb5e065e83 else 0) else (if j = 669 then 0x6d77612934a6dce88fff32595eaded68667 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 537 then (if j < 368 then (if j < 347 then (if j < 342 then (if j < 340 then (if j < 339 then (if j = 338 then 0x8030d75a357862498d8077d998fc01c074d else 0) else (if j = 339 then 0x803158122f71a0e9419f76d8c92001c1f50 else 0)) else (if j < 341 then (if j = 340 then 0x8031d82e6b6f1f29916a7818390801c2f55 else 0) else (if j = 341 then 0x8030470a057563e9d5a57999c93801bef3c else 0))) else (if j < 344 then (if j < 343 then (if j = 342 then 0x803167c62f63e21a2d977998a94001bdf4f else 0) else (if j = 343 then 0x80317722586fdf6a099a7c98792001bdf4d else 0)) else (if j < 345 then (if j = 344 then 0x8031b80a326a2129cd927598f90001bd36d else 0) else (if j < 346 then (if j = 345 then 0x8031e7567d6f9f9a1d6079d8d8ec01bdb60 else 0) else (if j = 346 then 0x8032b7ea4662de7a19b97a17d92401bab6e else 0))))) else (if j < 363 then (if j < 361 then (if j < 360 then (if j = 347 then 0x8039281a9b5e9f6add257e56590c01b3795 else 0) else (if j = 360 then 0x8007a6ea829556b9d58563626a3801e0e3b else 0)) else (if j < 362 then (if j = 361 then 0x8006c7ba4f93d5a9a5a860222a4001e523a else 0) else (if j = 362 then 0x8007f6e64b99d9a9b98363a1da4c01e3a35 else 0))) else (if j < 365 then (if j < 364 then (if j = 363 then 0x800825e27c985a1a257665a23a3801e2630 else 0) else (if j = 364 then 0x80061742339a58b925b75f226a5401e4a39 else 0)) else (if j < 366 then (if j = 365 then 0x800596ba5b96587949bd5fa31a3801e3636 else 0) else (if j < 367 then (if j = 366 then 0x8007a74a5991980a317865219a3001e5e30 else 0) else (if j = 367 then 0x800627e2328e9a2971956321ba2001e4242 else 0)))))) else (if j < 509 then (if j < 422 then (if j < 371 then (if j < 369 then (if j = 368 then 0x8006966e5594d889f5ad61e27a3401e722a else 0) else (if j = 369 then 0x800477622a90d8b969ce5ea29a2c01e7e34 else 0)) else (if j < 376 then (if j = 371 then 0x8006b66e209e9bc96dad61624a5001e662d else 0) else (if j = 376 then 0x800556ea4194dc499d7e64e22a2c01e4630 else 0))) else (if j < 460 then (if j < 459 then (if j = 422 then 0x803207bde467a3d9f9c77799293c01bb35d else 0) else (if j = 459 then 0x8002d67a5b97d3ca41da4f65897401cb6e1 else 0)) else (if j < 463 then (if j = 460 then 0x800455fa3d9095dab5f75065194001ceae6 else 0) else (if j < 508 then (if j = 463 then 0x80008682669a1109e2084d25a99001c8eeb else 0) else (if j = 508 then 0x8003969e378c941af1f14d65094001cfeee else 0))))) else (if j < 526 then (if j < 522 then (if j < 521 then (if j = 509 then 0x80050645fa7c18eb9e0c4fe438e001d36fb else 0) else (if j = 521 then 0x803ff1b57ffa6ad8795b7a958e26792761f else 0)) else (if j < 524 then (if j = 522 then 0x803ff42586f5e717a53d7254de8e1637655 else 0) else (if j < 525 then (if j = 524 then 0x803ff2fda3f8a956b5737694ce56293ae33 else 0) else (if j = 525 then 0x803ff45d7ff662b6ddac71140ecde841a61 else 0)))) else (if j < 529 then (if j < 527 then (if j = 526 then 0x803ff6d132f065c535a86dd46ea5bc4ae7b else 0) else (if j = 527 then 0x803ff534baf668d781ab73561e4a1e3664f else 0)) else (if j < 530 then (if j = 529 then 0x803ff544f7f32c06119b74d5be1e133be4f else 0) else (if j < 536 then (if j = 530 then 0x803ff43cd8f5abe611f47715be0a2e3a236 else 0) else (if j = 536 then 0x800b06da63b75367a1e9849baa3c01a2320 else 0))))))) else (if j < 601 then (if j < 557 then (if j < 541 then (if j < 539 then (if j < 538 then (if j = 537 then 0x80358b160265da4562a7486529041dffe36 else 0) else (if j = 538 then 0x80352a19e45edfc576c24be4d92c1bffe26 else 0)) else (if j < 540 then (if j = 539 then 0x8034ca51bf735f8526a04de4e8f805ffe3f else 0) else (if j = 540 then 0x8034ba86046e9e94de814da3c8d424ffe3c else 0))) else (if j < 554 then (if j < 542 then (if j = 541 then 0x8035199996696155eecf4ee549300fffe1e else 0) else (if j = 542 then 0x80347939e26da3652a9a4f63c9200affe3c else 0)) else (if j < 555 then (if j = 554 then 0x8035ca1a275d1d25d29b472479381effe37 else 0) else (if j < 556 then (if j = 555 then 0x80354a32346a9d65726649a378f825ffe47 else 0) else (if j = 556 then 0x803548d1ea5de315fabc4ba4897402ffe34 else 0))))) else (if j < 561 then (if j < 559 then (if j < 558 then (if j = 557 then 0x8034f9b6005fdf85f2a14e6398f844ffe13 else 0) else (if j = 558 then 0x80348946066f622566714fa2e8f420ffe3d else 0)) else (if j < 560 then (if j = 559 then 0x8034f85dea6423d646a25063592c2bffe1c else 0) else (if j = 560 then 0x803618e2305a60e65a8c48e3a9601fffe33 else 0))) else (if j < 573 then (if j < 571 then (if j = 561 then 0x80359999dc669ee642a64aa4e93c10ffe30 else 0) else (if j = 571 then 0x8036563d85ffe3c56d5665190e48909825e else 0)) else (if j < 599 then (if j = 573 then 0x803716e577ffe434956862982e88929ae59 else 0) else (if j < 600 then (if j = 599 then 0x803ff8a493efe08649e568953ec98f4ee96 else 0) else (if j = 600 then 0x803ff674faf5a465d5cf6e155e89c14d263 else 0)))))) else (if j < 753 then (if j < 605 then (if j < 603 then (if j < 602 then (if j = 601 then 0x803ff8b859ea273559fa6c55de59ae4ae8c else 0) else (if j = 602 then 0x803ff828dced20c4ca206ad45ec98e54689 else 0)) else (if j < 604 then (if j = 603 then 0x803ff80433eaa6e586476ed60e41cf48e6e else 0) else (if j = 604 then 0x803ffc5042e81a74823b62154ed133622c2 else 0))) else (if j < 607 then (if j < 606 then (if j = 605 then 0x803ff7609fef6a940a127115ce19d54b261 else 0) else (if j = 606 then 0x803ff9984af06404d60d69964e598457e87 else 0)) else (if j < 630 then (if j = 607 then 0x803ffa8c31e32533c2506e168df9f046664 else 0) else (if j < 631 then (if j = 630 then 0x8000174dfa61af849295666515aae4831bb else 0) else (if j = 631 then 0x8000192dea377536a9f5646505c6cb889c0 else 0))))) else (if j < 762 then (if j < 755 then (if j < 754 then (if j = 753 then 0x8000150a2d8a24bde4a744dcda1d4ff7172 else 0) else (if j = 754 then 0x800013e64e86e26e64e2455d2a293bfb96a else 0)) else (if j < 760 then (if j = 755 then 0x8000149a4482e31df8df461d0a1d3ffbd67 else 0) else (if j < 761 then (if j = 760 then 0x8002a4624c77240f20bb44dcaa053effd69 else 0) else (if j = 761 then 0x800015225887a21e2c98439daa213af757e else 0)))) else (if j < 780 then (if j < 778 then (if j = 762 then 0x80001412697b60bf90bb445da9f990f8929 else 0) else (if j = 778 then 0x800017e53576a105ab815c15dabd29d4a07 else 0)) else (if j < 781 then (if j = 780 then 0x800017b54388628507485e159ad134cd213 else 0) else (if j < 782 then (if j = 781 then 0x800018a934869eb6131c62962ac141c5a0f else 0) else (if j = 782 then 0x800018914093a06572ed6455dadd45bf61c else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 0 16 := by
  exact threshold_segment 306 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 16 16 := by
  exact threshold_segment 306 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 32 16 := by
  exact threshold_segment 306 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 48 16 := by
  exact threshold_segment 306 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 64 16 := by
  exact threshold_segment 306 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 80 16 := by
  exact threshold_segment 306 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 96 16 := by
  exact threshold_segment 306 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 112 16 := by
  exact threshold_segment 306 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 128 16 := by
  exact threshold_segment 306 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 144 16 := by
  exact threshold_segment 306 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 160 16 := by
  exact threshold_segment 306 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 176 16 := by
  exact threshold_segment 306 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 192 16 := by
  exact threshold_segment 306 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 208 16 := by
  exact threshold_segment 306 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 224 16 := by
  exact threshold_segment 306 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 240 16 := by
  exact threshold_segment 306 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 256 16 := by
  exact threshold_segment 306 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 272 16 := by
  exact threshold_segment 306 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 288 16 := by
  exact threshold_segment 306 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 304 16 := by
  exact threshold_segment 306 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 320 16 := by
  exact threshold_segment 306 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 336 16 := by
  exact threshold_segment 306 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 352 16 := by
  exact threshold_segment 306 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 368 16 := by
  exact threshold_segment 306 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 384 16 := by
  exact threshold_segment 306 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 400 16 := by
  exact threshold_segment 306 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 416 16 := by
  exact threshold_segment 306 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 432 16 := by
  exact threshold_segment 306 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 448 16 := by
  exact threshold_segment 306 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 306 oHint uHint (306+k)) 464 13 := by
  exact threshold_segment 306 oHint uHint 464 13 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 306 307 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row306

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
