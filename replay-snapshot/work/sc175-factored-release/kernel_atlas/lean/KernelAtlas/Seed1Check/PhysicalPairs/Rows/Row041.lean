import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row041

private def oHint (j : Nat) : Nat := (if j < 619 then (if j < 508 then (if j < 460 then (if j < 440 then (if j < 84 then (if j = 83 then 0xb1f161bbff013d47dda72430ebbc68efd3a else 0) else (if j < 85 then (if j = 84 then 0xacb28223a7007d78c5aa21afcbb865f2d4e else 0) else (if j = 85 then 0xae74b17ff402fff7d98e14b27b9c56fdd42 else 0))) else (if j < 458 then (if j = 440 then 0xcc9d319b4fb997b3970b587ff9d8f10dafd else 0) else (if j < 459 then (if j = 458 then 0xb2206ab18d22a6cbdde7a726e8a401af210 else 0) else (if j = 459 then 0xb31f3aa99c27e5cbe9d2a96628c401b31fa else 0)))) else (if j < 463 then (if j < 461 then (if j = 460 then 0xb0e0ba29aa22e71b1218a0e6a8e401b320d else 0) else (if j < 462 then (if j = 461 then 0xb1a17acd8e2ba66b21f1a2e7589801b0e16 else 0) else (if j = 462 then 0xb1e02a059d1ee76bf9ffa8a5c8fc01b15fd else 0))) else (if j < 464 then (if j = 463 then 0xb3605a71912ae66bb1e2a965c8ec01b39f5 else 0) else (if j < 465 then (if j = 464 then 0xb0a08a2da21da77b6e18a326a8d401b1610 else 0) else (if j = 465 then 0xb0a189f99420e84b4621a36648f401b1a0c else 0))))) else (if j < 578 then (if j < 575 then (if j < 509 then (if j = 508 then 0xb25fda999a22e6eba9eaa66658d001b1a06 else 0) else (if j < 510 then (if j = 509 then 0xb0a0aa3d9618e8ab6e20a2a698dc01b0a15 else 0) else (if j = 510 then 0xb42039cd9f39a33b4214a6e7288c01b020e else 0))) else (if j < 576 then (if j = 575 then 0x2614572c60f059a79e9330091a7d5affeca else 0) else (if j < 577 then (if j = 576 then 0x2a9376689fee9d5836293a483a8175ffe90 else 0) else (if j = 577 then 0x3853876878e11c38764a3b0c5a5547ffe83 else 0)))) else (if j < 581 then (if j < 579 then (if j = 578 then 0x35d2b79c7ee79a476284350a9af939ffe9e else 0) else (if j < 580 then (if j = 579 then 0x3a9256dcbee7ddb8120f4049aaed48ffe72 else 0) else (if j = 580 then 0x469287cc98dc1c683236410d6ac11effe66 else 0))) else (if j < 582 then (if j = 581 then 0x36d216e8a0e2def84a1b3aca9ac162ffe6a else 0) else (if j < 583 then (if j = 582 then 0x3dd207ec63dc19d80a94340d6add34ffe81 else 0) else (if j = 583 then 0x43114748b8dedd283a1d3ecbab1939ffe5a else 0)))))) else (if j < 632 then (if j < 625 then (if j < 622 then (if j < 620 then (if j = 619 then 0xb930300669a068f61ed7497d89592e25ee3 else 0) else (if j < 621 then (if j = 620 then 0xbb2f10063fa82b163ab54d3b19e54e262b7 else 0) else (if j = 621 then 0xbe72504247ae2ae566bc42bff9413a212e3 else 0))) else (if j < 623 then (if j = 622 then 0xb630b006479c2a265aeb4ebc88c1711d6e5 else 0) else (if j < 624 then (if j = 623 then 0xb07140068495a6067305507bd8814126f01 else 0) else (if j = 624 then 0xb72eb006249a6b6706d44e3a49c1791e6bf else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0xaf6f4006359568f756ed5538490587212da else 0) else (if j < 627 then (if j = 626 then 0xb9f3000625aae9a626dd47bdb92d611cae5 else 0) else (if j = 627 then 0xbdb1900600a82d0642d2463dc99d86152c8 else 0))) else (if j < 629 then (if j = 628 then 0xb0f4a0065997a676672048feb8155d17b2e else 0) else (if j < 630 then (if j = 629 then 0xb42fe0060d986b5722ef4ffa4931a416ed0 else 0) else (if j = 630 then 0xbd3431d2d88ba4b223913d7ff9dd2217710 else 0))))) else (if j < 651 then (if j < 648 then (if j < 646 then (if j = 632 then 0xb76fa0068097a485cb434f791a098919ebc else 0) else (if j < 647 then (if j = 646 then 0x2cd1774433e85c57ea9a308afa9150ffeaf else 0) else (if j = 647 then 0x39d286a4a6e21f990ded43cb3a5158ffe60 else 0))) else (if j < 649 then (if j = 648 then 0x4611a6f0c0dd9f98eddc470c3ab533ffe4e else 0) else (if j < 650 then (if j = 649 then 0x4510c66cdddc6239759947cb5ad54fffe32 else 0) else (if j = 650 then 0x3d50b7785bdddd58765f390d1aad3affe77 else 0)))) else (if j < 654 then (if j < 652 then (if j = 651 then 0x3a4fb7985ce559c77eaf318b4b552dffe97 else 0) else (if j < 653 then (if j = 652 then 0x4490d8046be1da978e853b8cbb2d07ffe87 else 0) else (if j = 653 then 0x4c9097d890d8d9b89e583e4e5b1d14ffe56 else 0))) else (if j < 656 then (if j < 655 then (if j = 654 then 0x3ccef6dc9fe45ea80a2e398a3b5548ffe69 else 0) else (if j = 655 then 0x4d4fd6b8e6d960098da8468c5b3533ffe2b else 0)) else (if j < 657 then (if j = 656 then 0x50cf1744bedd5909022f420d0b8d0dffe46 else 0) else (if j = 657 then 0x4dceb73ca1d9d9d996273ccdfb6924ffe3d else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 421 then (if j < 244 then (if j < 126 then (if j < 115 then (if j < 78 then (if j < 76 then (if j = 75 then 0x800019aab5555ae6a6385ca7a920aabc232 else 0) else (if j = 76 then 0x800016de906e98583a6d5666d934b6b7a58 else 0)) else (if j < 113 then (if j = 78 then 0x8000141ef57711a9ea944ee70950bdb6669 else 0) else (if j < 114 then (if j = 113 then 0x8000172990845d4816b67d62e8fd1d9de02 else 0) else (if j = 114 then 0x8000177dbc8fe426b2338123398540945d3 else 0)))) else (if j < 118 then (if j < 117 then (if j = 115 then 0x800018dda7a3de36461d8663c9415b84de8 else 0) else (if j = 117 then 0x8000179db8969a5766838063d8f93d8fa02 else 0)) else (if j < 122 then (if j = 118 then 0x800017f9b8891be7528e8323b8cd35951f7 else 0) else (if j < 124 then (if j = 122 then 0x800017f97875a068768b8062b9250da09f7 else 0) else (if j = 124 then 0x80001799c68b5f57c63c8063c9592e931ee else 0))))) else (if j < 166 then (if j < 143 then (if j < 127 then (if j = 126 then 0x800018a9a18623f70e178623297134931d6 else 0) else (if j = 127 then 0x800017c5eb8760c702378324192d3e931da else 0)) else (if j < 151 then (if j = 143 then 0x8000197559682777a64b949a85a22390238 else 0) else (if j < 165 then (if j = 151 then 0x80001a2d206ba7379e4e97da25661d91e3e else 0) else (if j = 165 then 0x80001d74c7645d575e98991d15f5b78c263 else 0)))) else (if j < 200 then (if j < 172 then (if j = 166 then 0x80001c912352a0b7029e98dbf649ce8426c else 0) else (if j < 187 then (if j = 172 then 0x8038dffe251aaac2d20b521fbac5a5b21a5 else 0) else (if j = 187 then 0x803ffdc5d34c65d621a83de13a716bd998c else 0))) else (if j < 204 then (if j = 200 then 0x8000191548706bf77214951a556e3b93a21 else 0) else (if j < 242 then (if j = 204 then 0x800019a5435d65a8ca59949ab58e1c8ea46 else 0) else (if j = 242 then 0x80001e94a6685ed5faa2951ce635ac8e667 else 0)))))) else (if j < 264 then (if j < 252 then (if j < 246 then (if j < 245 then (if j = 244 then 0x80001b95346d21f68e6b945c1671db85a5f else 0) else (if j = 245 then 0x80001ed4c1535e5642bf9a9c2651a68b667 else 0)) else (if j < 247 then (if j = 246 then 0x80001bbd7f4963269a8d99db269ddc80265 else 0) else (if j < 250 then (if j = 247 then 0x80001b515e64a4765e59959b86ade881e59 else 0) else (if j = 250 then 0x80001be13757622796679b1c4655d683657 else 0)))) else (if j < 255 then (if j < 254 then (if j = 252 then 0x80001d20b06ae1876268981d261dc789658 else 0) else (if j = 254 then 0x80001ed46b5a2136ceaa961ce61db88a26e else 0)) else (if j < 259 then (if j = 255 then 0x80001e8087572297028b9a1cb645b78925e else 0) else (if j < 261 then (if j = 259 then 0x80001decea61a2055299975b5675db83666 else 0) else (if j = 261 then 0x80001e4cfe4662162ea29bdbb699b187261 else 0))))) else (if j < 372 then (if j < 326 then (if j < 292 then (if j = 264 then 0x80001b59865c62f5a6939e1ab65e0577266 else 0) else (if j = 292 then 0x800019b5d868dbf916137d6256195f962aa else 0)) else (if j < 357 then (if j = 326 then 0x800015e2607793da3e7e58a1982908d4a24 else 0) else (if j < 359 then (if j = 357 then 0x80001886ad9a9f3a144a86a5ca3cbf71a69 else 0) else (if j = 359 then 0x80001752b19162cba01a82a54a14b97a66f else 0)))) else (if j < 375 then (if j < 373 then (if j = 372 then 0x800018c69395e348f06d88e46a3cb779a61 else 0) else (if j < 374 then (if j = 373 then 0x80001976639c5e5711238ca3da58da7025a else 0) else (if j = 374 then 0x800017aabb8d224a3c6d84a56a0cc177669 else 0))) else (if j < 385 then (if j = 375 then 0x800019828a969f7728f58da47a2ccd72e58 else 0) else (if j < 418 then (if j = 385 then 0x80001b32945e1df649a8a629668968821b9 else 0) else (if j = 418 then 0x8001f372af6f077ffe464e9f47e905ef619 else 0))))))) else (if j < 569 then (if j < 469 then (if j < 451 then (if j < 442 then (if j < 441 then (if j = 421 then 0x8000152a71758abd5671551f47ad3edee18 else 0) else (if j = 441 then 0x8000188e80955f29c0a287a4ea18d173a66 else 0)) else (if j < 449 then (if j = 442 then 0x800018fe779dd787e1618a251a38e96b25f else 0) else (if j < 450 then (if j = 449 then 0x80001ab6499d98e34e319761ca64fe6b246 else 0) else (if j = 450 then 0x8000197e6d95da973d638e245a10e96de59 else 0)))) else (if j < 453 then (if j < 452 then (if j = 451 then 0x800019da449d18c56dea90e2da50fc6be51 else 0) else (if j = 452 then 0x800019f253959fe64d4790a32a30dd72e52 else 0)) else (if j < 454 then (if j = 453 then 0x800019da5a971f64eda18fe28a40ed7264f else 0) else (if j < 455 then (if j = 454 then 0x80001a2e739b1724720792e38a2cfb6a64d else 0) else (if j = 455 then 0x80001a5e529d5233fa809721fa311767a48 else 0))))) else (if j < 562 then (if j < 516 then (if j < 512 then (if j = 469 then 0x80001aae976ed8c6c9b8a4a9067177809c1 else 0) else (if j = 512 then 0x8000136ad35eb62cac4873e664b2d251e74 else 0)) else (if j < 518 then (if j = 516 then 0x8000159688517698295978a644fecd4d670 else 0) else (if j < 537 then (if j = 518 then 0x800015aa8165f6c870f477e604f6c453669 else 0) else (if j = 537 then 0x8035affd3687d6954df0d99f57a1a36258f else 0)))) else (if j < 566 then (if j < 564 then (if j = 562 then 0x803ff83f4c760cb70a3e9153c63eae69a99 else 0) else (if j < 565 then (if j = 564 then 0x803ff7335058d24786799ad396128a6baa1 else 0) else (if j = 565 then 0x803ff87b54690f56ca409c1455f6915febe else 0))) else (if j < 567 then (if j = 566 then 0x803ff7875b568dc7d695a41465968e5dac2 else 0) else (if j < 568 then (if j = 567 then 0x803ff94fb977459719f395531652b961ea2 else 0) else (if j = 568 then 0x803ff8ef9c698a06b632a0d3c5d2965a6cc else 0)))))) else (if j < 644 then (if j < 588 then (if j < 572 then (if j < 571 then (if j = 569 then 0x803ff8d7677206c75a569b5485b6b95aab9 else 0) else (if j = 571 then 0x803ff883127c0cf6766e9c55c56aa656ad9 else 0)) else (if j < 573 then (if j = 572 then 0x803ff787137e8eb676889394c5b6b165eb1 else 0) else (if j < 574 then (if j = 573 then 0x803ff8f34c880d25961e9394b5f6aa5e6c6 else 0) else (if j = 574 then 0x803ff7e797734e46263298927622af646ad else 0)))) else (if j < 636 then (if j < 591 then (if j = 588 then 0x8002b302e166705ef00174655512b757270 else 0) else (if j = 591 then 0x800015369065b6ea688377a58506c75266c else 0)) else (if j < 637 then (if j = 636 then 0x8000184e63986695217d6ea519aa0087d6e else 0) else (if j < 638 then (if j = 637 then 0x800018e649a3a35531786f24c9edfc8596b else 0) else (if j = 638 then 0x80001866a58ca895cd1c67e5f961f98d980 else 0))))) else (if j < 708 then (if j < 703 then (if j < 645 then (if j = 644 then 0x80001931f9a81f2535e5776429edf680d69 else 0) else (if j = 645 then 0x800018f26994e4c555716fe5297e068756f else 0)) else (if j < 706 then (if j = 703 then 0x803ff20dffad17e7bb5d5b2638002a947b0 else 0) else (if j < 707 then (if j = 706 then 0x803f3abc6b8fdb1443e651647848019efd8 else 0) else (if j = 707 then 0x8000180650a2e4f4cda86f64e9edfb86964 else 0)))) else (if j < 747 then (if j < 745 then (if j = 708 then 0x800018ce0fab5e256dde73e41a1df48196b else 0) else (if j < 746 then (if j = 745 then 0x803ff7c060bf97858fd45423b804229dfcc else 0) else (if j = 746 then 0x803a495801c459a51fb159e197f077a077c else 0))) else (if j < 748 then (if j = 747 then 0x8034bc20019c9be53f7760616814c59533c else 0) else (if j < 749 then (if j = 748 then 0x80329bf001a39bc5077460a11814d998320 else 0) else (if j = 749 then 0x80336c34019d5c94ff7061603804da99f27 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 41 oHint uHint (41+k)) 736 6 := by
  decide +kernel


theorem checked : Rows 41 42 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row041

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
