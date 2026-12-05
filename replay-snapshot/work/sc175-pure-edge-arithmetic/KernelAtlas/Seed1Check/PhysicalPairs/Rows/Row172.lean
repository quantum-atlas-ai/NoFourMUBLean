import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row172

private def oHint (j : Nat) : Nat := (if j < 716 then (if j < 713 then (if j < 684 then (if j = 680 then 0x5e2baffcda4adf09a1a89920f5bdf0bbd3b else 0) else (if j = 684 then 0x64e99ffcb64e616919bb8865060df8b2149 else 0)) else (if j < 714 then (if j = 713 then 0x5a2a6ffcff41df99a59e99dff611dcb755a else 0) else (if j = 714 then 0x67684ffcf03c63e8c9b57c24470df8ad958 else 0))) else (if j < 718 then (if j < 717 then (if j = 716 then 0x57aa6ffced411fc9d5a3959ff5f5d6c1550 else 0) else (if j = 717 then 0x50ea0ffd113ddeca29879f1df5e5babfd6f else 0)) else (if j < 723 then (if j = 718 then 0x572a0ffd3a28a02a4196991c86e1cabc15e else 0) else (if j = 723 then 0x4fe9cffd5d22e06ab16ca25a56edaabcd76 else 0))))

private def uHint (j : Nat) : Nat := (if j < 481 then (if j < 345 then (if j < 229 then (if j < 200 then (if j < 192 then (if j < 190 then (if j = 189 then 0x803f250ad080552af1dfffd3257a1c30e8a else 0) else (if j < 191 then (if j = 190 then 0x803ff4e309915469d9b9fb51d58a2e30e9a else 0) else (if j = 191 then 0x803e1436ad88190acde2ffd5a4d61b33682 else 0))) else (if j < 193 then (if j = 192 then 0x803e5526ca91956a4dbbffd2959e1736679 else 0) else (if j < 194 then (if j = 193 then 0x803ff3fae19655ba61d0f4d01699fc42679 else 0) else (if j = 194 then 0x803ff4d6ed8b564ac599fdcfe5f2073ae94 else 0)))) else (if j < 210 then (if j < 203 then (if j = 200 then 0x80001a2d5d62a9166e5dbde0e2aeba59a2a else 0) else (if j < 208 then (if j = 203 then 0x8005bd31f950a275120cffe6e21a4f05aa2 else 0) else (if j = 208 then 0x80001c71e3596025f21ec5a9831a2f34687 else 0))) else (if j < 213 then (if j < 212 then (if j = 210 then 0x80001d1dfb5f9e0581ffd0e8a30a183228c else 0) else (if j = 212 then 0x80001ce5e55e5ee5e203cee823422730e85 else 0)) else (if j < 214 then (if j = 213 then 0x80001e220b5fdcf511dbe1e7f29e092c296 else 0) else (if j = 214 then 0x80001da5f05addb5adf5d868130e152c292 else 0))))) else (if j < 296 then (if j < 270 then (if j < 231 then (if j = 229 then 0x800018ab694261885938a73af2b62368d41 else 0) else (if j < 232 then (if j = 231 then 0x800017c36f3c2508bd33b8b931de3a6653e else 0) else (if j = 232 then 0x800017f3724663a85d2ab139a2463066146 else 0))) else (if j < 294 then (if j = 270 then 0x80128ffda34ce704f57ff9de03961f2ae8b else 0) else (if j < 295 then (if j = 294 then 0x8000195d92797622ee1aa827a3ea9e3467d else 0) else (if j = 295 then 0x800019497080370399eca567a412a932e78 else 0)))) else (if j < 340 then (if j < 301 then (if j = 296 then 0x800018ed8b8075837e069b68f416b336274 else 0) else (if j < 303 then (if j = 301 then 0x8000197d9d753782a612a8292396a631280 else 0) else (if j = 303 then 0x80001969926ff4c33641a527244e9f32a7e else 0))) else (if j < 343 then (if j < 342 then (if j = 340 then 0x8038ab23334c8bc931bcf26fa0064938e06 else 0) else (if j = 342 then 0x803efb87291fcdca1e02fa3130061734212 else 0)) else (if j < 344 then (if j = 343 then 0x803b3abf3a3f8b4965fbf86f80063838e00 else 0) else (if j = 344 then 0x803acb930e3e8b69d1daf3b070063c34613 else 0)))))) else (if j < 399 then (if j < 369 then (if j < 364 then (if j < 346 then (if j = 345 then 0x8039bb8f3446ca3965c3f8af1006453460c else 0) else (if j < 362 then (if j = 346 then 0x803d1b3f32394969d1fff530f00636375fe else 0) else (if j = 362 then 0x80001698f69f68f80658b2d3f46eab6369c else 0))) else (if j < 365 then (if j = 364 then 0x80001760d79ea8b78e6dbc52744ea75dab3 else 0) else (if j < 367 then (if j = 365 then 0x800016e1119aa837b260b05304cea0642a8 else 0) else (if j = 367 then 0x8000173cfd9ba7b7a266b413b476a663e9e else 0)))) else (if j < 376 then (if j < 370 then (if j = 369 then 0x80001744dd9ba797de79b292948ea064ab4 else 0) else (if j < 371 then (if j = 370 then 0x8000175c93a4aaa77282c1cf5476aa5bac9 else 0) else (if j = 371 then 0x8000165caea8ec47be68bf8fc476b85bebc else 0))) else (if j < 378 then (if j < 377 then (if j = 376 then 0x8000165102a22a57ba50af11950eab6769b else 0) else (if j = 377 then 0x80001720e2a16a571e69b8cf8506a661eb2 else 0)) else (if j < 398 then (if j = 378 then 0x80001660eaa22997f2629c8e368281796a2 else 0) else (if j = 398 then 0x801a47ca2095dda775d0e071b006bb1da27 else 0))))) else (if j < 463 then (if j < 402 then (if j < 400 then (if j = 399 then 0x801b17f6507ce077b5bed9723006bf25619 else 0) else (if j < 401 then (if j = 400 then 0x801b07b24b75e3d7b5bdd971d006bc28e15 else 0) else (if j = 401 then 0x80171826397660a869b6dd32e006ac2760c else 0))) else (if j < 460 then (if j < 459 then (if j = 402 then 0x801cc7023e8061b7d9e4dd305006be25a29 else 0) else (if j = 459 then 0x803f346292698e76f3ff8134a0b6263cf6b else 0)) else (if j < 462 then (if j = 460 then 0x803ff3ee93700dc773ed87b3e08a203c770 else 0) else (if j = 462 then 0x803ed512a1638f1643ff7af3b13a1a42b67 else 0)))) else (if j < 477 then (if j < 464 then (if j = 463 then 0x803fb4c693684de6cfff7f73112a2140366 else 0) else (if j < 465 then (if j = 464 then 0x803ff4469a6ccdf6fff88335205a1a3bf82 else 0) else (if j = 465 then 0x803ff4c29c6c8d66d7eb82b410aa1b3e776 else 0))) else (if j < 479 then (if j < 478 then (if j = 477 then 0x80170879f4939b8805d7e6723006ab1b620 else 0) else (if j = 478 then 0x801927ce1687602781ebe1719006b220a22 else 0)) else (if j < 480 then (if j = 479 then 0x80195786058f5c8885e6e5f0a006ad1f22b else 0) else (if j = 480 then 0x801967c20482e18865c5e2710006af23620 else 0))))))) else (if j < 618 then (if j < 562 then (if j < 508 then (if j < 484 then (if j < 482 then (if j = 481 then 0x8018778de09e5c577a10eab08006ab18a34 else 0) else (if j < 483 then (if j = 482 then 0x801577e9ac961e183606ef30b006991a62c else 0) else (if j = 483 then 0x8015a79a147d9f7869f4e431e0069c25218 else 0))) else (if j < 485 then (if j = 484 then 0x8014c7edd58e9b68d1ffecf10006951e623 else 0) else (if j < 486 then (if j = 485 then 0x8018e6d1e190dfd83a12eaef8006a41ee34 else 0) else (if j = 486 then 0x80160795c1a098387628f23000069817a35 else 0)))) else (if j < 523 then (if j < 509 then (if j = 508 then 0x803ff5028966cb4793f87fb410da293af76 else 0) else (if j < 520 then (if j = 509 then 0x803ff4fa896b8b87afdc837420962039f83 else 0) else (if j = 520 then 0x80089347c4942008f8ea5f3ff4fab15194c else 0))) else (if j < 529 then (if j < 524 then (if j = 523 then 0x8004b2efa1976298e8ef5afff546ba51d41 else 0) else (if j = 524 then 0x8005a31bb99c22986cd960bff532ba4b149 else 0)) else (if j < 531 then (if j = 529 then 0x8000130fa89ce4f84cca5bffa596c64a93f else 0) else (if j = 531 then 0x8000149fb986e00888e6922956e6c75394e else 0))))) else (if j < 568 then (if j < 565 then (if j < 563 then (if j = 562 then 0x80001e598c6b5d156e03cea7b556c3125e6 else 0) else (if j < 564 then (if j = 563 then 0x80001d094d70a1164a0bbee5365eb01b9fa else 0) else (if j = 564 then 0x80001d25566ae1a5ce29bde5362ebc1ae00 else 0))) else (if j < 566 then (if j = 565 then 0x80001d516d772015c9efc627656ebe1adeb else 0) else (if j < 567 then (if j = 566 then 0x80001c55597b21b63dfcbaa685e2ab235fb else 0) else (if j = 567 then 0x80001ed9a47a5a250dd6dcaac40ac5101d8 else 0)))) else (if j < 571 then (if j < 569 then (if j = 568 then 0x80001d1d7f829f45c1ccc86964cab51f5e2 else 0) else (if j < 570 then (if j = 569 then 0x80001d9d7f7a1d65e1e2cc688516b2195e7 else 0) else (if j = 570 then 0x80001cd95e6ce2260616b7a496aabc205ef else 0))) else (if j < 573 then (if j < 572 then (if j = 571 then 0x80001cf1787a9fc629dbc06735d6ad215e2 else 0) else (if j = 572 then 0x80001d657c6c1f55e60bc0e60636b61b1ea else 0)) else (if j < 574 then (if j = 573 then 0x80001e0da8779d0575c7cee944fac4175cd else 0) else (if j = 574 then 0x80001db19775de953decbd670602ab265d5 else 0)))))) else (if j < 659 then (if j < 639 then (if j < 636 then (if j < 630 then (if j = 618 then 0x80150761becb4beae5cbe7e7a0069442e42 else 0) else (if j < 631 then (if j = 630 then 0x80356acddf9714474e0effe760369e27238 else 0) else (if j = 631 then 0x802d6c6dd8685e4a0918e0af6006a12da25 else 0))) else (if j < 637 then (if j = 636 then 0x8002475950a11eb979f8fda2a007301be34 else 0) else (if j < 638 then (if j = 637 then 0x800757d945a6dbd981f9fda32007291d62e else 0) else (if j = 638 then 0x800027a57e97e0e9bdacffe010d7111da37 else 0)))) else (if j < 642 then (if j < 640 then (if j = 639 then 0x800017256097a1f9ddd1f96160931f20a34 else 0) else (if j < 641 then (if j = 640 then 0x800677e95a9f9b9a1ddcfee2d0071f1e633 else 0) else (if j = 641 then 0x8007f72533a41ca9c226f164a0072525e29 else 0))) else (if j < 644 then (if j < 643 then (if j = 642 then 0x8008977d48a19af96638ef6540071d25631 else 0) else (if j = 643 then 0x800ae79d29a7d9a9ba35f0a500071f26e28 else 0)) else (if j < 645 then (if j = 644 then 0x800c97e548a4d8193e48ede620071326e2e else 0) else (if j = 645 then 0x800017e95c9cddc999e4fbe050ab1f20637 else 0))))) else (if j < 667 then (if j < 662 then (if j < 660 then (if j = 659 then 0x803ffb6e684527f619a0e3d019f60534217 else 0) else (if j < 661 then (if j = 660 then 0x803ffb0a9736eb45c5a4d70cfb31ef3ba24 else 0) else (if j = 661 then 0x803ffada7d42293569d5dd8fca65e73b21c else 0))) else (if j < 665 then (if j < 664 then (if j = 662 then 0x803ffba27753a29591c1f410b872113561c else 0) else (if j = 664 then 0x803ffb468a45266591c4e60f49a9fd39222 else 0)) else (if j < 666 then (if j = 665 then 0x803ffb4aa353a405ad8eed0ee8d60a38238 else 0) else (if j = 666 then 0x803ffbe68951e4755597f7cde8ea1832621 else 0)))) else (if j < 707 then (if j < 668 then (if j = 667 then 0x803ffb62af49a67515a4e54b7a2df53fe2e else 0) else (if j < 669 then (if j = 668 then 0x803ffb069e4969958d7cdb4bcaeded3ee2d else 0) else (if j = 669 then 0x803ffb4e7153a5c4ade3f04fe935f339a14 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x800896e567a45b49363af0a55007192562f else 0) else (if j = 708 then 0x800d77595fa9d4e98263eaa650070a2ca2a else 0)) else (if j < 710 then (if j = 709 then 0x800c16a14da659396a71e4e70007122e228 else 0) else (if j = 710 then 0x800c173d62bf4cb71b30e0e66007073c617 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 172 oHint uHint (172+k)) 608 3 := by
  decide +kernel


theorem checked : Rows 172 173 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row172

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
