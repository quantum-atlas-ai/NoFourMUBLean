import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row035

private def oHint (j : Nat) : Nat := (if j < 620 then (if j < 509 then (if j < 462 then (if j < 459 then (if j < 458 then (if j = 440 then 0xb6e322172d975cc51ae070bb47a5d6006c4 else 0) else (if j = 458 then 0xb423ab599d15a72b32089d6a87fc01aae3b else 0)) else (if j < 460 then (if j = 459 then 0xb562db4db41aa5bb1dfc9daa681801aca2c else 0) else (if j < 461 then (if j = 460 then 0xb1249a9dc916270a324a95aad83401aae48 else 0) else (if j = 461 then 0xb1e57b59aa1ee67a2e22972b87e401a964f else 0)))) else (if j < 464 then (if j < 463 then (if j = 462 then 0xb4232aa9ac1227bb4e219f29485801ace28 else 0) else (if j = 463 then 0xb4a40b09ab1de68aca119daa083401ac62c else 0)) else (if j < 465 then (if j = 464 then 0xb1a3eab5b91127aaa241986a483001abe41 else 0) else (if j < 508 then (if j = 465 then 0xb0e50a79ad14e8aa624e98e9d84801aba43 else 0) else (if j = 508 then 0xb4638b2db814e6fae2139b6a782401aa23d else 0))))) else (if j < 579 then (if j < 576 then (if j < 575 then (if j = 509 then 0xb1a41abdb00ba90aaa4798aa083c01aaa49 else 0) else (if j = 575 then 0x1ed2a61089f996c862883c001b1d9ffcec9 else 0)) else (if j < 577 then (if j = 576 then 0x25d22548d1f419e9262446801b15b9fb688 else 0) else (if j < 578 then (if j = 577 then 0x30d1f66098ead8c93e4942046af97cffe89 else 0) else (if j = 578 then 0x2d10b69c96f3d6f802863c819bb574ffea7 else 0)))) else (if j < 582 then (if j < 580 then (if j = 579 then 0x3310a5b8e0f19a28fa0e47c11b9983ffe76 else 0) else (if j < 581 then (if j = 580 then 0x409106e4b4e4d928e23947060b6d4cffe6c else 0) else (if j = 581 then 0x2e5035c4bfed5ac9362241c20b71a0ffe6c else 0))) else (if j < 583 then (if j = 582 then 0x365027087ae71628ba993a457b9965ffe87 else 0) else (if j < 619 then (if j = 583 then 0x3ccf863cd7e8d9192a1e4503cbd16fffe5c else 0) else (if j = 619 then 0xbcebb00de7aeedc7de625c7a6965f30069c else 0)))))) else (if j < 647 then (if j < 625 then (if j < 622 then (if j < 621 then (if j = 620 then 0xbf2b8005c9b3f027c24c5cf919e9fe0127f else 0) else (if j = 621 then 0xbdadd08dccbb2e07464b56fc591df5006a2 else 0)) else (if j < 623 then (if j = 622 then 0xb5ed3015d7a92d08028e5ffa088a11006ad else 0) else (if j < 624 then (if j = 623 then 0xb3ecc005f6a3eae8429a6138f8a9f505ab8 else 0) else (if j = 624 then 0xb8ab7029c0a52ef862786077e97a1a00689 else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0xb16c3005c4a02cc8c69d647698da1b04aa4 else 0) else (if j < 627 then (if j = 626 then 0xb86e9079a9b4ecf7ee725afa38fe0e006a4 else 0) else (if j = 627 then 0xb82d80b5a5b02e47de6f5c79890e260068e else 0))) else (if j < 629 then (if j = 628 then 0xaf2f3089c7a569c85aae5ef9f80e0e006d5 else 0) else (if j < 646 then (if j = 629 then 0xb22cb059b0a2ad58869c62b798ba340069b else 0) else (if j = 646 then 0x224f06084ff59898c69c39019b4990ffeb5 else 0))))) else (if j < 652 then (if j < 649 then (if j < 648 then (if j = 647 then 0x3310f578cbeadbaa01f24ac38af18effe61 else 0) else (if j = 648 then 0x409035d0e3e61bd9e9dd4cc4fb5963ffe52 else 0)) else (if j < 650 then (if j = 649 then 0x3f8f554501e45d8a85a44d443b8181ffe32 else 0) else (if j < 651 then (if j = 650 then 0x360ea65878e919895e5f3f853b5d6fffe7a else 0) else (if j = 651 then 0x320d468073f2d6383eb039025c2566ffe9c else 0)))) else (if j < 655 then (if j < 653 then (if j = 652 then 0x3e4ec71080ed57b81a8a4244abf136ffe8d else 0) else (if j < 654 then (if j = 653 then 0x488ef6ecaee255d97a5644c74bd93effe54 else 0) else (if j = 654 then 0x354c9598bef05a791e2d41416c1d87ffe68 else 0))) else (if j < 656 then (if j = 655 then 0x49ce75990be19b0ac9aa4c457bed61ffe27 else 0) else (if j < 657 then (if j = 656 then 0x4e0d8620e2e694ca322649c5cc4d3bffe3d else 0) else (if j = 657 then 0x4b0d1624c5e394dada2143c70c2d4fffe34 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 452 then (if j < 204 then (if j < 124 then (if j < 114 then (if j < 72 then (if j < 70 then (if j = 67 then 0x80001aaa72525d876dea7762b869689f5fa else 0) else (if j = 70 then 0x800015d2689712f93e4966e388c94e9ea32 else 0)) else (if j < 75 then (if j = 72 then 0x80001b86713920571e027a22785d5aa11fe else 0) else (if j < 113 then (if j = 75 then 0x80001a468d551d264a2d74a3889d4d9f607 else 0) else (if j = 113 then 0x80001775a08f1ec6ea9e915ea8e1cb85db1 else 0)))) else (if j < 117 then (if j < 115 then (if j = 114 then 0x800017d9d299e5358a1c951f0941f77b984 else 0) else (if j = 115 then 0x8000195dc0af5ea516029c5fc8da2169193 else 0)) else (if j < 118 then (if j = 117 then 0x8000181dc9a21b463e67961fb8b1fb74dae else 0) else (if j < 122 then (if j = 118 then 0x80001865cc955d460e70979fa895ed7b5a4 else 0) else (if j = 122 then 0x800018398c8121f73e73929e8909b8899a9 else 0))))) else (if j < 151 then (if j < 127 then (if j < 126 then (if j = 124 then 0x80001805dc962076a61d945fb90de879d9e else 0) else (if j = 126 then 0x80001901bd9224d5d1fc991f2929eb7a988 else 0)) else (if j < 142 then (if j = 127 then 0x8000182a01926225ca17966028edf37a58c else 0) else (if j < 143 then (if j = 142 then 0x800019b1546deb468229a61494aa9e95dfe else 0) else (if j = 143 then 0x800019b14a62e9f7324ca655047eab9020a else 0)))) else (if j < 199 then (if j < 196 then (if j = 151 then 0x80001a750c6629972e53a894b44e9c93a13 else 0) else (if j < 197 then (if j = 196 then 0x800019218371e97759f4a2d545028a991f2 else 0) else (if j = 197 then 0x800018697b772f56c1daa294e4daa99a9df else 0))) else (if j < 200 then (if j = 199 then 0x8000185d8d6b6ca7dde1a29564ceae96de6 else 0) else (if j < 201 then (if j = 200 then 0x800019493c6aee571611a594d45abd94df5 else 0) else (if j = 201 then 0x80001975895da907e612a594c4d2a292dfc else 0)))))) else (if j < 373 then (if j < 259 then (if j < 231 then (if j < 205 then (if j = 204 then 0x800019e13457e8286256a655945ea78e215 else 0) else (if j = 205 then 0x80001a056064e7d79e1ea694c4be8f95206 else 0)) else (if j < 232 then (if j = 231 then 0x803425aa0839b738e9fb8e9b240fff43201 else 0) else (if j < 240 then (if j = 232 then 0x8034560a0045364871e98c5bf3e3ff42a0b else 0) else (if j = 240 then 0x8034d56d8b463619b235909c63c3ff3fe09 else 0)))) else (if j < 347 then (if j < 292 then (if j = 259 then 0x80001da0f95de2e57295a056861a337ea62 else 0) else (if j = 292 then 0x800019a5d96cdd08ae1180a2d62d808a29e else 0)) else (if j < 357 then (if j = 347 then 0x8035761244419bae41e960d2f82968ffddf else 0) else (if j < 372 then (if j = 357 then 0x8000191a8e999d7894c69d1f19698161e32 else 0) else (if j = 372 then 0x80001972729362972cee9d5e0969796922f else 0))))) else (if j < 418 then (if j < 375 then (if j < 374 then (if j = 373 then 0x800019e64e9a5c95d98fa09d79859261a2b else 0) else (if j = 374 then 0x8000187a948d210870ea99ded9418067e35 else 0)) else (if j < 385 then (if j = 375 then 0x80001a0e71951df5a56ea25de95d8d62a29 else 0) else (if j < 386 then (if j = 385 then 0x80001b6e8c5e9d26659fb167b59ddf78d92 else 0) else (if j = 386 then 0x80001ab677605cf7719faca7c599f0759a0 else 0)))) else (if j < 449 then (if j < 441 then (if j = 418 then 0x8001d392aa72860ffe4a501c289cfdf021c else 0) else (if j < 442 then (if j = 441 then 0x8000191e61941d98491c9c9e99458964634 else 0) else (if j = 442 then 0x80001962629d555709bb9ede796d9b5e22e else 0))) else (if j < 450 then (if j = 449 then 0x80001afe459a57126a87a9db2989b45d620 else 0) else (if j < 451 then (if j = 450 then 0x800019ee5895187619cda25dd9419f5f62c else 0) else (if j = 451 then 0x80001a2a399b16b49642a3dc5981ab5f628 else 0))))))) else (if j < 565 then (if j < 537 then (if j < 469 then (if j < 454 then (if j < 453 then (if j = 452 then 0x80001a663e929ec501b2a39ce9619563628 else 0) else (if j = 453 then 0x80001a5249945e13be01a25c2975a264626 else 0)) else (if j < 455 then (if j = 454 then 0x80001a8e679954d37666a6dcb959b25ca23 else 0) else (if j < 466 then (if j = 455 then 0x80001a9a509acfb34ad1a9db295dc65b623 else 0) else (if j = 466 then 0x80001ada81679cf601caabe7a5adec7759e else 0)))) else (if j < 511 then (if j < 470 then (if j = 469 then 0x80001ae6916f97b6e9b2afe77581ea7719e else 0) else (if j = 470 then 0x80001a82896618b725daac67a579f5759a7 else 0)) else (if j < 515 then (if j = 511 then 0x80001586945b785878f79222c36b6e3de43 else 0) else (if j < 517 then (if j = 515 then 0x800017664e58b2658de992a333e7483f244 else 0) else (if j = 517 then 0x800016e64c5d7806f94392e233a3663f241 else 0))))) else (if j < 554 then (if j < 539 then (if j < 538 then (if j = 537 then 0x80367ffd2c8815c599f2dc9df66e3754d89 else 0) else (if j = 538 then 0x80366ffd3681d80561ebe09d969a245757e else 0)) else (if j < 540 then (if j = 539 then 0x8037bffd2290186571bbe29d166a1c5cd7b else 0) else (if j < 541 then (if j = 540 then 0x8037effd41911884d1bee29cd67e1d5b57e else 0) else (if j = 541 then 0x8036cffd0f8857f5fdd2e3dd56762459975 else 0)))) else (if j < 562 then (if j < 555 then (if j = 554 then 0x8037fffd268a981579d0e61ce6723a4f985 else 0) else (if j < 561 then (if j = 555 then 0x8039dffd2e98d9451d92eadbd6523252d83 else 0) else (if j = 561 then 0x80380ffd0191d8060db3e85c96523b5257d else 0))) else (if j < 563 then (if j = 562 then 0x803ff84f5c704a779240b1cb6527865ca43 else 0) else (if j < 564 then (if j = 563 then 0x803ff816f8684d27fe8ebc0d745f884fa60 else 0) else (if j = 564 then 0x803ff7335e53d0781278b7cb55135960e4d else 0)))))) else (if j < 586 then (if j < 570 then (if j < 567 then (if j < 566 then (if j = 565 then 0x803ff87f68640d27523fbc0be4c37452665 else 0) else (if j = 566 then 0x803ff78f6c530be85292c28be4736f51e68 else 0)) else (if j < 568 then (if j = 567 then 0x803ff97bc972033795f6b48b152f8d5564c else 0) else (if j < 569 then (if j = 568 then 0x803ff907ae6507b73231c0cb74937f4ca71 else 0) else (if j = 569 then 0x803ff8ef7a6d4487d256bb4c5487964d660 else 0)))) else (if j < 572 then (if j < 571 then (if j = 570 then 0x803ff7471a6f93466287b70cd4a75e58e6f else 0) else (if j = 571 then 0x803ff87f29780aa6f66dbe0d64239047a7d else 0)) else (if j < 573 then (if j = 572 then 0x803ff77f2479cca70288b34cc4ab8258a5b else 0) else (if j < 574 then (if j = 573 then 0x803ff8fb63830a96221eb54c94bb8c4ee6d else 0) else (if j = 574 then 0x803ff803a86e4c06a632b18b854b5d5be63 else 0))))) else (if j < 637 then (if j < 594 then (if j < 593 then (if j = 586 then 0x800014eaac5a38aad46e92e1f36f713e244 else 0) else (if j = 593 then 0x8003a432a274b05dd0018a21e3e3414ba43 else 0)) else (if j < 597 then (if j = 594 then 0x800015ea6c4f3876e999912343777736e52 else 0) else (if j < 636 then (if j = 597 then 0x800015ce62587a666d849022e34b8538a53 else 0) else (if j = 636 then 0x800018a23e9aa6a4b19a8761895a7071d3f else 0)))) else (if j < 644 then (if j < 638 then (if j = 637 then 0x8000192a24a46394c1998860f98e6e6f93f else 0) else (if j < 642 then (if j = 638 then 0x800018be7b8f68455d3f81e2691e6376d52 else 0) else (if j = 642 then 0x800018e9f89e230509e48c60f9566d6e144 else 0))) else (if j < 707 then (if j = 644 then 0x80001969d8a79f94e6008f6069766a6b943 else 0) else (if j < 708 then (if j = 707 then 0x8000184e2ea4252461c487a1399a6d71536 else 0) else (if j = 708 then 0x80001901efaa5e8519fc8a6099b65c6dd49 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 35 oHint uHint (35+k)) 736 12 := by
  decide +kernel


theorem checked : Rows 35 36 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row035

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
