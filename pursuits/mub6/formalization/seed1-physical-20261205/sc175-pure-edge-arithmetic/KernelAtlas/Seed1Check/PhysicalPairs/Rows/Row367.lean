import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row367

private def oHint (j : Nat) : Nat := (if j < 572 then (if j < 550 then (if j < 543 then (if j < 534 then (if j < 532 then (if j = 531 then 0x7b3d83bcbced7ff42d8d41569e77c376c3f else 0) else (if j < 533 then (if j = 532 then 0x7a3e04785af77ff315da39598e57df78013 else 0) else (if j = 533 then 0x773e53fc56f47ff405cd44d71e9bd37042b else 0))) else (if j < 535 then (if j = 534 then 0x74be047c5ff17fc3f1ba3adb2e5bbd7d401 else 0) else (if j < 536 then (if j = 535 then 0x6e3be5903feaff93d5bc3a9d4e5f8083801 else 0) else (if j = 536 then 0x7aff832100fffbc419702cd6dfa7eb6a44f else 0)))) else (if j < 546 then (if j < 544 then (if j = 543 then 0x76bdd53013fb7c832a1235dd1de7ed75801 else 0) else (if j < 545 then (if j = 544 then 0x797e245c4afdfd9385e136590e77ff6903d else 0) else (if j = 545 then 0x75fa063c01f0fa430639401dad33ad78c2f else 0))) else (if j < 548 then (if j < 547 then (if j = 546 then 0x71fee4f834fe7f3369bd2c1c9ecfe674801 else 0) else (if j = 547 then 0x6ffa86601aea7c734e003b1f6d9f8884401 else 0)) else (if j < 549 then (if j = 548 then 0x6df4682c01d5b553d6474da19c3b2b86845 else 0) else (if j = 549 then 0x70f9766c01ea7c236e12431cddbf7c7ac35 else 0))))) else (if j < 565 then (if j < 553 then (if j < 551 then (if j = 550 then 0x6e7a063001e7fbc41a05459d6dc3787c822 else 0) else (if j < 552 then (if j = 551 then 0x6838f70001e43a1441f33c619d9f5785c08 else 0) else (if j = 552 then 0x6d37276401e17633fe3241e27c9f6184021 else 0))) else (if j < 563 then (if j < 562 then (if j = 553 then 0x68b1f8d001cbb1a4ee3e51e31bfef587c5f else 0) else (if j = 562 then 0xb653fffe3346c80ab581b9cc5465e3d5ded else 0)) else (if j < 564 then (if j = 563 then 0xb3d3affdeb434a7ac9acbb0d9415c1dc9f0 else 0) else (if j = 564 then 0xb7145ffe0d3bcc9a9d90b5cb54a9dcdadee else 0)))) else (if j < 568 then (if j < 566 then (if j = 565 then 0xb2d3fffe0c4a4c1a0d83b54cf471cdd85fd else 0) else (if j < 567 then (if j = 566 then 0xb3550ffde1458c7a25b5adce446dcddd1f5 else 0) else (if j = 567 then 0xb2554ffe3d55076a0172ae8dd4b1f4cfdf5 else 0))) else (if j < 570 then (if j < 569 then (if j = 568 then 0xb1553ffe02534bc9898dabcea47dd6d6604 else 0) else (if j = 569 then 0xb2554ffe0850083a35a3b00ef455dad5df7 else 0)) else (if j < 571 then (if j = 570 then 0xb8d3bffe0f424d4a6578c08a8431c1da20d else 0) else (if j = 571 then 0xb2d42ffdee4f4a7a19a4b74ed3e9bad9609 else 0)))))) else (if j < 695 then (if j < 688 then (if j < 633 then (if j < 573 then (if j = 572 then 0xbad52ffe1d46c8eacd83bf0af421dad7dff else 0) else (if j < 574 then (if j = 573 then 0xb4942ffe30550999e965bacce421d0d2e0e else 0) else (if j = 574 then 0xb8551ffe314d8ba9cd67b30b4499e7d6606 else 0))) else (if j < 634 then (if j = 633 then 0x255317119d9dc7d703deffdaeb804d33a63 else 0) else (if j < 635 then (if j = 634 then 0x25515791e18b477687e8ffdaeb48473c257 else 0) else (if j = 635 then 0x33506739ec850b46b7c5ffda6a70503ee81 else 0)))) else (if j < 691 then (if j < 689 then (if j = 688 then 0x42d048260278cba7038cffd859b88748e71 else 0) else (if j < 690 then (if j = 689 then 0x351217f5c4928767539fffd95a94853d258 else 0) else (if j = 690 then 0x39d15701a2a0c7a7afa9ffd7aabc813927c else 0))) else (if j < 693 then (if j < 692 then (if j = 691 then 0x2c8f96fdc79d4586ffe0ffd8ab6c5736e76 else 0) else (if j = 692 then 0x3f5077d19ca94407ef83ffd6fa84ab36676 else 0)) else (if j < 694 then (if j = 693 then 0x44109815cc8d09b77f77ffd849c09e40a77 else 0) else (if j = 694 then 0x4dcf8825d681cc974777ffd6c9609b4868c else 0))))) else (if j < 702 then (if j < 698 then (if j < 696 then (if j = 695 then 0x5350180da0974977ff60ffd51964c444e8a else 0) else (if j < 697 then (if j = 696 then 0x3f0ea735c097c8d733afffd72a70763de91 else 0) else (if j = 697 then 0x350f67e9bc9a867723a5ffd96a987b35680 else 0))) else (if j < 700 then (if j < 699 then (if j = 698 then 0x460ed85a08798b672376ffd8e9609243a87 else 0) else (if j = 699 then 0x474e47dd839d4aa73b8fffd759cc8b3c2a9 else 0)) else (if j < 701 then (if j = 700 then 0x544f7931948b4b07835affd63908c74568a else 0) else (if j = 701 then 0x568e89757581cf36db76ffd608dca049aae else 0)))) else (if j < 705 then (if j < 703 then (if j = 702 then 0x4f4db82174a44857578effd4d9d0a63eea9 else 0) else (if j < 704 then (if j = 703 then 0x574f287d21ac89c7e36fffd4295cc53eeb0 else 0) else (if j = 704 then 0x5f0f49913e978b677f63ffd3a8d8d9482a0 else 0))) else (if j < 745 then (if j < 706 then (if j = 705 then 0x564e19dcffa989573b77ffd4d934c73dab2 else 0) else (if j = 706 then 0x658f0c30a390cea68f79ffd31850dd4b2bb else 0)) else (if j < 747 then (if j = 745 then 0x658edae87bae0bd73f7fffd1e8b0e2442cd else 0) else (if j = 747 then 0x73125d84019fd2669b4ce912f7f122546c5 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 465 then (if j < 460 then (if j < 440 then (if j < 421 then (if j = 420 then 0x803ff859427ff3508b4e5b2c052b4f908f5 else 0) else (if j = 421 then 0x803ff75d8a73a1941bb25fed753f36904e3 else 0)) else (if j < 458 then (if j = 440 then 0x803ff500b49eee487a94662a86cf0b838ec else 0) else (if j < 459 then (if j = 458 then 0x803ff8bcf77cb77645e661afea152198969 else 0) else (if j = 459 then 0x803ff7056c93b0b5ca0e696e2a5d3494958 else 0)))) else (if j < 462 then (if j < 461 then (if j = 460 then 0x803ff5c54a8d6f866a8268ef3a75398c160 else 0) else (if j = 461 then 0x803ff7b90f93b135d63469307a052e90d5c else 0)) else (if j < 463 then (if j = 462 then 0x803ff6d13784f4863a325dee5acd3898951 else 0) else (if j < 464 then (if j = 463 then 0x803ff69d449ead860249606eeac14f9453d else 0) else (if j = 464 then 0x803ff6d1267a35665656662f4a592391170 else 0))))) else (if j < 682 then (if j < 509 then (if j < 508 then (if j = 465 then 0x803ff674f48772f69e815defeab53e91155 else 0) else (if j = 508 then 0x803ff77517896fa70a335f2fea654492d58 else 0)) else (if j < 521 then (if j = 509 then 0x803ff754c67174f79e6f5c70ca5d358f96f else 0) else (if j < 527 then (if j = 521 then 0x8000151e3f6ca99bb144861aa61a7ba719b else 0) else (if j = 527 then 0x800016c1d86ce96af57183dae63a75a759c else 0)))) else (if j < 687 then (if j < 685 then (if j = 682 then 0x80001b5cd8a4a7a56dead4d70819fa579de else 0) else (if j = 685 then 0x80001e0048a0e7f48619e01657f5f0531e3 else 0)) else (if j < 710 then (if j = 687 then 0x80001c5c9ea6a6d50606d9572819f1569d8 else 0) else (if j < 719 then (if j = 710 then 0x80001509c89cdba6db1041ed4a2a0093151 else 0) else (if j = 719 then 0x80091ffc87846603ba22d3599809db5c9cf else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 367 oHint uHint (367+k)) 400 16 := by
  decide +kernel


theorem checked : Rows 367 368 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row367

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
