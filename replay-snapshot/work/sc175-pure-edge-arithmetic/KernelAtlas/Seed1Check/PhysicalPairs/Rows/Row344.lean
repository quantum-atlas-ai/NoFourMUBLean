import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row344

private def oHint (j : Nat) : Nat := (if j < 560 then (if j < 538 then (if j < 525 then (if j < 522 then (if j < 521 then (if j = 520 then 0x62adf75c4da0f389b998a0e6c981e0b0401 else 0) else (if j = 521 then 0x602ce7e401a7b279bdb5a0e71989eaab405 else 0)) else (if j < 523 then (if j = 522 then 0x692d89440199eee9bdcea7e878f5b8ae420 else 0) else (if j < 524 then (if j = 523 then 0x666e08d01096f0e989d4aaa7e905c3b1801 else 0) else (if j = 524 then 0x68ae59000193ef7a1dd4b468a8b59eb040b else 0)))) else (if j < 528 then (if j < 526 then (if j = 525 then 0x6cecea48018f6ca959f4ac2818bda4ae437 else 0) else (if j = 526 then 0x6fad9ac801862a39a20eb6e8e84586adc3f else 0)) else (if j < 529 then (if j = 528 then 0x6d6cda800189ab79620eafe83881a2acc3f else 0) else (if j < 530 then (if j = 529 then 0x6b6d09a4018eac3a05fbb46878619faa83a else 0) else (if j = 530 then 0x6aac19c0018eac39be08b1a7c885a9a8847 else 0))))) else (if j < 554 then (if j < 540 then (if j < 539 then (if j = 538 then 0xd5a44ae5db2b8ea74fff7739d2b8a5d19dc else 0) else (if j = 539 then 0xd425cafd8c420dc747ff7cba724cb0cd1e0 else 0)) else (if j < 541 then (if j = 540 then 0xd4a6aac9d3384de6f7ff6e7c6264bdca1f2 else 0) else (if j < 542 then (if j = 541 then 0xd924ab6d7b368d67e3ff8477823c99dbdcf else 0) else (if j = 542 then 0xdca59b0dc02d4fd733ff79b8625c94dd1e5 else 0)))) else (if j < 557 then (if j < 555 then (if j = 554 then 0xcc28590a162f907787ff6a7e3364b7bedd8 else 0) else (if j < 556 then (if j = 555 then 0xcb69f8fe0437d02777ff657f332cc9bcde2 else 0) else (if j = 556 then 0xd8259a55e12490a7b7ff7a38130491db5c8 else 0))) else (if j < 558 then (if j = 557 then 0xd866fac9db28ce37afff6d7ae274b0d55eb else 0) else (if j < 559 then (if j = 558 then 0xd8e88a69c9310fd773ff6dfae26caed59eb else 0) else (if j = 559 then 0xdd27aabdbd250ff803ff7577f27096e39db else 0)))))) else (if j < 674 then (if j < 605 then (if j < 600 then (if j < 561 then (if j = 560 then 0xce29d8b61327d217fbff69bca388aec8dcb else 0) else (if j = 561 then 0xd06859bdb83a4ef7ffff767b82e8b1cb5c8 else 0)) else (if j < 602 then (if j = 600 then 0x6fec2ab801896909de0cb46838418da8864 else 0) else (if j < 604 then (if j = 602 then 0x6fec4bb8018167d94225b3e808598faa05d else 0) else (if j = 604 then 0x726b8c6c017f2339823eb427d8198ba6086 else 0)))) else (if j < 607 then (if j < 606 then (if j = 605 then 0x6dec8ac4018168b9f227bca8681186a7059 else 0) else (if j = 606 then 0x706b5b540183a59a022cb727f8058ba3885 else 0)) else (if j < 672 then (if j = 607 then 0x702bebf80178a4e9e241bb68080183a4878 else 0) else (if j < 673 then (if j = 672 then 0x8a71f6daa45e09a8536bffd51890a55ea78 else 0) else (if j = 673 then 0x8cb1b78ec9454d784348ffd39834b064286 else 0))))) else (if j < 680 then (if j < 676 then (if j < 675 then (if j = 674 then 0x89b21672a86089d89364ffd31890ae61684 else 0) else (if j = 675 then 0x8c7126c69e594bf86760ffd3884caf63e83 else 0)) else (if j < 677 then (if j = 676 then 0x883245de977207b8cf64ffd378a4af5d28a else 0) else (if j < 679 then (if j = 677 then 0x8732f67aa065c988b751ffd27890b65d296 else 0) else (if j = 679 then 0x8a71e6c6a05b0bf89b4bffd2c848b760a95 else 0)))) else (if j < 685 then (if j < 682 then (if j = 680 then 0x86330742516c4ae88b4cffd0d864c65c6af else 0) else (if j < 683 then (if j = 682 then 0x8b71659a916d8a68ff57ffd19848bb63e98 else 0) else (if j = 683 then 0x87f2555e847988793754ffd07874c260aa6 else 0))) else (if j < 687 then (if j = 685 then 0x883235de5d7a0a28ff4dffd0b858c45f6ab else 0) else (if j < 715 then (if j = 687 then 0x8c3174827e8109399b4dffcf4810cb666b1 else 0) else (if j = 715 then 0x87b285bdf89489392f53ffcd282cdd60ad1 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 666 then (if j < 593 then (if j < 475 then (if j < 470 then (if j = 466 then 0x803ff8d9416c339392b57ab079a8e57d5c6 else 0) else (if j < 471 then (if j = 470 then 0x803ff80959672e454ed1777009d4fd789cd else 0) else (if j = 471 then 0x803ff7e990742c9482b9822f7984ef78dcc else 0))) else (if j < 587 then (if j < 536 then (if j = 475 then 0x803ff745766e6c5502f986306954e1715e5 else 0) else (if j = 536 then 0x800016b66093de29e54b72d856bab5b2980 else 0)) else (if j < 592 then (if j = 587 then 0x803014ea40bea34d60017f133c6a4a65dd4 else 0) else (if j = 592 then 0x803ff591d1e4e8c700ee7e4a6fd2825858e else 0)))) else (if j < 660 then (if j < 654 then (if j < 651 then (if j = 593 then 0x803435ca2ac1ac5a6c0177916d1669631d3 else 0) else (if j = 651 then 0x803937396ce9d9364dfa73952ffe0757980 else 0)) else (if j < 657 then (if j = 654 then 0x8039767197ebd817e1a379939ffe095797e else 0) else (if j = 657 then 0x8039465d7af3897a79e877933ffe2053d80 else 0))) else (if j < 664 then (if j < 662 then (if j = 660 then 0x800014adcb7962692eb75e6b0a4dc48d149 else 0) else (if j = 662 then 0x800015f5788f9ae91ada5e6ada39b38dd61 else 0)) else (if j < 665 then (if j = 664 then 0x800015b194841e98faca5eaafa29bb8d55b else 0) else (if j = 665 then 0x800015f9b7929dd8c674606a1a49c68a95c else 0))))) else (if j < 703 then (if j < 695 then (if j < 668 then (if j = 666 then 0x80001555d3909968e2cb5caaba5dc88b557 else 0) else (if j < 694 then (if j = 668 then 0x80001409e88f20f8c69c5b6b6a91d48913f else 0) else (if j = 694 then 0x80001c0c92ae6734961ebf93e83a1f661fb else 0))) else (if j < 701 then (if j < 700 then (if j = 695 then 0x80001c6472b1e644f611c1d5585a0b651e8 else 0) else (if j = 700 then 0x80013d9001b86624a631c414c8320d641f3 else 0)) else (if j < 702 then (if j = 701 then 0x8004fdd001b526744240bd14c80a1b67200 else 0) else (if j = 702 then 0x80001c9081af24e43a47be94082e1167a05 else 0)))) else (if j < 739 then (if j < 705 then (if j < 704 then (if j = 703 then 0x8000adac01afe5e4ea3fc155883608649f4 else 0) else (if j = 704 then 0x8006ce6801b2e5441a42bfd6883600675e6 else 0)) else (if j < 706 then (if j = 705 then 0x8003cdec01b06474aa54bd15a8120867201 else 0) else (if j = 706 then 0x800d6e8401aaa4147256b2d80812026c9f4 else 0))) else (if j < 745 then (if j < 740 then (if j = 739 then 0x800016531f73a527bd415a6b69122f7f170 else 0) else (if j = 740 then 0x8000167f965925871d4d59ef0922227a552 else 0)) else (if j < 746 then (if j = 745 then 0x800b8ed401a22414a657b5585815fb6b9ef else 0) else (if j = 746 then 0x800e8ffc0a8fe4b45657b4d9e815ef6d9dd else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 344 oHint uHint (344+k)) 432 7 := by
  decide +kernel


theorem checked : Rows 344 345 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment pass336 (append_segment pass352 pass368)) (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)))))

end Row344

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
