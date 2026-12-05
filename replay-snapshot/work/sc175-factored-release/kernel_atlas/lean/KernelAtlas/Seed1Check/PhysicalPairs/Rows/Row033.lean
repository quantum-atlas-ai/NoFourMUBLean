import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row033

private def oHint (j : Nat) : Nat := (if j < 619 then (if j < 508 then (if j < 460 then (if j < 440 then (if j < 84 then (if j = 83 then 0xaab1f1cbdd057e67b5aa222c9b8c7dffd40 else 0) else (if j < 85 then (if j = 84 then 0xa3b2b25b7606fe3891b420eb4b6487ffd5a else 0) else (if j = 85 then 0xa13342479e12be579d9d1c2ccb0099ffd5e else 0))) else (if j < 458 then (if j = 440 then 0xc36241db46b09744071256bff999180e2ee else 0) else (if j < 459 then (if j = 458 then 0xb1a1dadd902066bb95f5a0a5d89c01ba612 else 0) else (if j = 459 then 0xb2e0ead1a124e5bb99e5a16528c401be200 else 0)))) else (if j < 463 then (if j < 461 then (if j = 460 then 0xafe25a51af20a6eac62999a5a8e001be213 else 0) else (if j < 462 then (if j = 461 then 0xb0233aed9528e65abe069ae6689801bba1d else 0) else (if j = 462 then 0xb2216a3d9c1ce74bce07a2e488f401bd1fd else 0))) else (if j < 464 then (if j = 463 then 0xb2a1fa999527e67b65f4a1a4b8e401bedfc else 0) else (if j < 465 then (if j = 464 then 0xb021ea5da51ba74b26249c6598d001bc612 else 0) else (if j = 465 then 0xafa2fa25981f283afe2e9ca518ec01bd210 else 0))))) else (if j < 578 then (if j < 575 then (if j < 509 then (if j = 508 then 0xb1e15ac19e20a6db65f89f6548cc01bce0a else 0) else (if j < 510 then (if j = 509 then 0xb0220a699b17687b262b9c2578d801bbe17 else 0) else (if j = 510 then 0xb2621a0da036e3baea1a9da6988c01b9e17 else 0))) else (if j < 576 then (if j = 575 then 0x20d246cc79f5978766ab34c18aed95ffed9 else 0) else (if j < 577 then (if j = 576 then 0x25d155f8baf45bb80a393f40aae9b2ffe9d else 0) else (if j = 577 then 0x3551f71890e41a185a643e860ab17bffe8f else 0)))) else (if j < 581 then (if j < 579 then (if j = 578 then 0x3211074896eb97973aa43843bb5d71ffeae else 0) else (if j < 580 then (if j = 579 then 0x3750b67cd7ec1b77f2294402cb4582ffe80 else 0) else (if j = 580 then 0x44d17784b1ddd9b82e5444478b1151ffe72 else 0))) else (if j < 582 then (if j = 581 then 0x33103684b7e71d281a343e03db259cffe75 else 0) else (if j < 583 then (if j = 582 then 0x3b5087a07ade9717f2b836875b4167ffe8c else 0) else (if j = 583 then 0x410fd6f0d0e1daa8223c41c56b7571ffe64 else 0)))))) else (if j < 646 then (if j < 625 then (if j < 622 then (if j < 620 then (if j = 619 then 0xb66fd00632a7a9b6aec0467c89a95f23ec6 else 0) else (if j < 621 then (if j = 620 then 0xb82f10060eaeeba6bea3497a8a157b242a2 else 0) else (if j = 621 then 0xbab2a02611b6ab15f6af3e3ff975671d6cd else 0))) else (if j < 623 then (if j = 622 then 0xb130d00619a2e9d6e2e14c3c58cd9b1b2d0 else 0) else (if j < 624 then (if j = 623 then 0xacb0e0064c9c668702f64dbb48c16f246e6 else 0) else (if j = 624 then 0xb3eed005f9a0eb7782c64bf9e9d1a21c6ac else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0xaaef70060c9b68a7cee752f85901ae1eac9 else 0) else (if j < 627 then (if j = 626 then 0xb4b34005f1b1e946bad6443db9359019ad2 else 0) else (if j = 627 then 0xb8320005d3af6c56ceca437db98db212eb7 else 0))) else (if j < 629 then (if j = 628 then 0xaaf49006209f6637031946be882d8d14b14 else 0) else (if j < 632 then (if j = 629 then 0xaf304005e49f2aa7a2ea4e3a6919cc14ac0 else 0) else (if j = 632 then 0xb3aff0065b9e24761f3b4afa0a09a8172ae else 0))))) else (if j < 652 then (if j < 649 then (if j < 647 then (if j = 646 then 0x28cf26e44ced1a77b2b23483eb0986ffebb else 0) else (if j < 648 then (if j = 647 then 0x3710c640bfe5dde8f5fe47c4eaa98dffe6a else 0) else (if j = 648 then 0x44906698d9e05d78e1f44ac64b0166ffe58 else 0))) else (if j < 650 then (if j = 649 then 0x434f4604f6dfa08959ad4b455b2d85ffe3a else 0) else (if j < 651 then (if j = 650 then 0x3b0ee72072e11b18567c3c46eb116cffe81 else 0) else (if j = 651 then 0x378dc73c75e996f756d334c48bc962ffea3 else 0)))) else (if j < 655 then (if j < 653 then (if j = 652 then 0x42cf87b085e4d7878aa63ec67b8939ffe94 else 0) else (if j < 654 then (if j = 653 then 0x4c4f9788abda96a8a6784188bb7545ffe5d else 0) else (if j = 654 then 0x3a0cd670b7e95c87d64c3cc34bc583ffe74 else 0))) else (if j < 657 then (if j < 656 then (if j = 655 then 0x4d0ea65900db9dd981c14a068b8968ffe30 else 0) else (if j = 656 then 0x514e16e4dbdf55f91a4c46472be540ffe4a else 0)) else (if j < 658 then (if j = 657 then 0x4e8d76e0bddbd7199a4540885bcd55ffe3f else 0) else (if j = 658 then 0x584fd524eed9d1cdf5c94b4a8ba11fffe2d else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 442 then (if j < 200 then (if j < 124 then (if j < 114 then (if j < 78 then (if j < 76 then (if j = 75 then 0x800019fe9a549bd6823a64e23964e0bfa14 else 0) else (if j = 76 then 0x8000171e746e59282e725da27974e1ba63c else 0)) else (if j < 113 then (if j = 78 then 0x80001416df78d1f9eea052a5999cc5b7652 else 0) else (if j = 113 then 0x8000172184875e97ceb8845d395947a55e5 else 0))) else (if j < 117 then (if j < 115 then (if j = 114 then 0x8000177db392e5466a3487dd89c1709adba else 0) else (if j = 115 then 0x800018ed9ca71f26061c8d9e49758f8a1cd else 0)) else (if j < 118 then (if j = 117 then 0x800017a5ad9a1b672283879e39416c95de5 else 0) else (if j < 122 then (if j = 118 then 0x80001801ae8c5d17028e8a1e2919639b5db else 0) else (if j = 122 then 0x800017f56c78e1b8268d869d097938a81db else 0))))) else (if j < 151 then (if j < 127 then (if j < 126 then (if j = 124 then 0x8000179dbe8e6077823986de49995f999d3 else 0) else (if j = 126 then 0x800018ad99896516c2168c5d99a965999bd else 0)) else (if j < 142 then (if j = 127 then 0x800017c5e48a61f6b634895eb9696f98dc1 else 0) else (if j < 143 then (if j = 142 then 0x8000199d61712a269a239a15058e559da19 else 0) else (if j = 143 then 0x800019955765a8a75a49995585765998e28 else 0)))) else (if j < 196 then (if j < 172 then (if j = 151 then 0x80001a591b69a8674a4d9c5525424f9b62e else 0) else (if j = 172 then 0x80385ffe291ba9f2de0e57dc6a9da6bed9b else 0)) else (if j < 197 then (if j = 196 then 0x800019159074682779f09795a5d646a060d else 0) else (if j < 199 then (if j = 197 then 0x8000185d867a2e56d5d5971545a268a19fa else 0) else (if j = 199 then 0x80001851976dab5801e19655b5a6659ea04 else 0)))))) else (if j < 326 then (if j < 249 then (if j < 204 then (if j < 201 then (if j = 200 then 0x8000192d486e2d572e0c99554542739c611 else 0) else (if j = 201 then 0x80001961956027980e12991535be549b21a else 0)) else (if j < 205 then (if j = 204 then 0x800019c1425a66b89256991605665197234 else 0) else (if j = 205 then 0x800019f16f67e677c21b9ad535a2449ce22 else 0))) else (if j < 262 then (if j < 259 then (if j = 249 then 0x80001a65b162a266b6519ad5b6de1f85a50 else 0) else (if j = 259 then 0x80001dbcf261e2c5169e971686ce0686a68 else 0)) else (if j < 264 then (if j = 262 then 0x80001b0d9e4ba776525a9b5616ea3f79659 else 0) else (if j < 292 then (if j = 264 then 0x80001b7d7e5c239542a09c97b6ae2276e6c else 0) else (if j = 292 then 0x80001985b56e9bf97a127b9fd6a147a5293 else 0))))) else (if j < 374 then (if j < 359 then (if j < 357 then (if j = 326 then 0x800015ee5975539a8a7f5a5bd83d2de121d else 0) else (if j = 357 then 0x800018b6989a5f99687b8f5e8a351579e4a else 0)) else (if j < 372 then (if j = 359 then 0x800017b29691234aac558ade3a110c8224f else 0) else (if j < 373 then (if j = 372 then 0x8000190e7c952407fca890dd4a350c81245 else 0) else (if j = 373 then 0x800019a2519bde46595c949cfa452d77a42 else 0)))) else (if j < 418 then (if j < 375 then (if j = 374 then 0x800017fea18d62c958a38d1e3a05177f24b else 0) else (if j = 375 then 0x800019b277965fd65d2d959d4a1d247a23f else 0)) else (if j < 421 then (if j = 418 then 0x800453aea26f08cffe2f519b082121f4215 else 0) else (if j < 441 then (if j = 421 then 0x800015027374094e066a529c87d93bea619 else 0) else (if j = 441 then 0x800018c669951f3900db8fde1a0d227b24a else 0))))))) else (if j < 569 then (if j < 516 then (if j < 452 then (if j < 450 then (if j < 449 then (if j = 442 then 0x8000191a659e16f76993925e2a253a72e45 else 0) else (if j = 449 then 0x80001aca3f9c18b2aa699e9aba395471a37 else 0)) else (if j < 451 then (if j = 450 then 0x800019a25a959a469d9b961d79f93c74e41 else 0) else (if j = 451 then 0x800019ee369c9844da22985bfa314d7323e else 0))) else (if j < 454 then (if j < 453 then (if j = 452 then 0x80001a1e40946055897f981c5a19317963d else 0) else (if j = 453 then 0x80001a0a4a961f9421d9975b9a254278e3b else 0)) else (if j < 455 then (if j = 454 then 0x80001a46669a56a3ce409adc6a09527123a else 0) else (if j < 512 then (if j = 455 then 0x80001a664a9c114376ba9e5afa016b6e23a else 0) else (if j = 512 then 0x8000131ed85e382d34167962248b025526f else 0))))) else (if j < 564 then (if j < 537 then (if j < 518 then (if j = 516 then 0x80001572844fb8b84d427da2f4cafe4da6d else 0) else (if j = 518 then 0x8000158e7e65b8d890d67ce284caf254665 else 0)) else (if j < 562 then (if j = 537 then 0x80363ffd358996855de7da1c8751d26399b else 0) else (if j < 563 then (if j = 562 then 0x803ff85f69700b870a449fcc5632ee6b296 else 0) else (if j = 563 then 0x803ff82f0466ce077e95a94e6586e85eab6 else 0)))) else (if j < 566 then (if j < 565 then (if j = 564 then 0x803ff74b6c5291578a80a7cc360eca6d69f else 0) else (if j = 565 then 0x803ff89373630e26ca46aa0cd5e6d561ab9 else 0)) else (if j < 567 then (if j = 566 then 0x803ff79778510cc7de9bb10cb596d2606bd else 0) else (if j < 568 then (if j = 567 then 0x803ff97bd471845715faa34bf63ef763a9e else 0) else (if j = 568 then 0x803ff90bb96408c6ba37ae8c35c6db5cec4 else 0)))))) else (if j < 637 then (if j < 573 then (if j < 571 then (if j < 570 then (if j = 569 then 0x803ff8f7856c85775a5ba94d45aaf95c6b4 else 0) else (if j = 570 then 0x803ff773266e5425ce8ea58dd5b6c766ec0 else 0)) else (if j < 572 then (if j = 571 then 0x803ff89732770ba67673aa8e555ee9582d2 else 0) else (if j = 572 then 0x803ff79f3078cd96768ea18dc5b2ee662ac else 0))) else (if j < 588 then (if j < 574 then (if j = 573 then 0x803ff9136c828bc59223a20d95e2eb5f2c0 else 0) else (if j = 574 then 0x803ff80bb16d8d362238a48ca616e2646ab else 0)) else (if j < 591 then (if j = 588 then 0x8005a332d268b01ee8017a211542cd5ee5f else 0) else (if j < 636 then (if j = 591 then 0x800015128f65390ab05a7ca204daf553a68 else 0) else (if j = 636 then 0x800018665299e6d4f98575e149be2289960 else 0))))) else (if j < 707 then (if j < 644 then (if j < 638 then (if j = 637 then 0x800018fe38a5238509817660d9fe208795d else 0) else (if j = 638 then 0x8000187e928e28d5a9256fa23982168f572 else 0)) else (if j < 703 then (if j = 644 then 0x80001945e9a95f251dee7de039f21c82d5f else 0) else (if j < 706 then (if j = 703 then 0x803ff2c1b6b396f763835e5e282c61a2ba9 else 0) else (if j = 706 then 0x803e2b642a979a23f7ff561c087c46ae3bc else 0)))) else (if j < 746 then (if j < 745 then (if j = 707 then 0x8000181a3fa46524a9b1766109fe1e88957 else 0) else (if j = 745 then 0x803ff8901bc4569527fb571ba84052ad7c2 else 0)) else (if j < 747 then (if j = 746 then 0x803819e001bed9a50fa95e9be830b3a9b55 else 0) else (if j < 749 then (if j = 747 then 0x80338c3c019cdb953374641c8840f09df22 else 0) else (if j = 749 then 0x80329c8c01995c64e772639c383cf5a2b14 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 33 oHint uHint (33+k)) 736 14 := by
  decide +kernel


theorem checked : Rows 33 34 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row033

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
