import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row047

private def oHint (j : Nat) : Nat := (if j < 475 then (if j < 468 then (if j < 387 then (if j < 385 then (if j = 384 then 0xa108c8fb41006163c373447927d82868780 else 0) else (if j < 386 then (if j = 385 then 0xa508a94757005fd3936d43fb17a04b5af83 else 0) else (if j = 386 then 0xa6ca78b344005e950b5c4c7a97a4425bb70 else 0))) else (if j < 466 then (if j < 388 then (if j = 387 then 0xae48d95749005c24e75a49bef7503351780 else 0) else (if j = 388 then 0xa587083f7d005e647f67407ac7f43655bac else 0)) else (if j < 467 then (if j = 466 then 0xafca7943350060a3778a4dbbd728225eb89 else 0) else (if j = 467 then 0xae48a8a3740060834f8045fa977035553bd else 0)))) else (if j < 471 then (if j < 469 then (if j = 468 then 0xb4c6c90b61005f033b95437e972405547cb else 0) else (if j < 470 then (if j = 469 then 0xb7c889436e005d03938347ff76f83a473b7 else 0) else (if j = 470 then 0xb10c08a754005ea48f6e523b07385251787 else 0))) else (if j < 473 then (if j < 472 then (if j = 471 then 0xb90c992332005c55336857bed6dc304e776 else 0) else (if j = 472 then 0xb345f853ab005b645b6c3f3f1780483c7da else 0)) else (if j < 474 then (if j = 473 then 0xb048e8275e005f34538849bbb7680e59fb3 else 0) else (if j = 474 then 0xbb0a28eb4b091ae52f514ffff6ec384539e else 0))))) else (if j < 612 then (if j < 608 then (if j < 476 then (if j = 475 then 0xbb8b883b50005d54ff83543e36e81a4dfa5 else 0) else (if j < 507 then (if j = 476 then 0xc149588b73005e0363a84c3f66b00c483e3 else 0) else (if j = 507 then 0xd3993af95af844f2fb07d159ce2c680071e else 0))) else (if j < 610 then (if j < 609 then (if j = 608 then 0x69ee1588e8913ff839736ea4bcd279235a9 else 0) else (if j = 609 then 0x69ade5c4bd923ff8b56c6d660c8e76219b2 else 0)) else (if j < 611 then (if j = 610 then 0x646e6614f7997ff7cd3a70228d4a8a2598e else 0) else (if j = 611 then 0x686e75c4ef92fff8594e70646cf27e20da3 else 0)))) else (if j < 615 then (if j < 613 then (if j = 612 then 0x6a2e05b5098dfff7e16970248d1265245a8 else 0) else (if j < 614 then (if j = 613 then 0x62ae4665139c7ff7411f6da2bdaa712818f else 0) else (if j = 614 then 0x646ea645109cfff7a5106e63dd727322d9a else 0))) else (if j < 617 then (if j < 616 then (if j = 615 then 0x60ef3658f8a63ff7b8f86be36d829220190 else 0) else (if j = 616 then 0x662e6600e999bff8253769e55d067521dae else 0)) else (if j < 618 then (if j = 617 then 0x61ae265cc49a7ff8014b6c23dd068b27591 else 0) else (if j = 618 then 0x52f1d6b50fb7fff5d4fc61a43f9e7a16d64 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 661 then (if j < 241 then (if j < 166 then (if j < 103 then (if j < 101 then (if j = 99 then 0x800018d1f7b19e64421e8960c9ba525e199 else 0) else (if j < 102 then (if j = 101 then 0x8000189a1da5dc44ae3a8961b9663c621a3 else 0) else (if j = 102 then 0x800018add4a55a356e718720d95a2d641c4 else 0))) else (if j < 136 then (if j < 104 then (if j = 103 then 0x80001989edaa9b54f21b8ca149723c5e1ac else 0) else (if j = 104 then 0x8000192a20ac6524298c8a2259d6286717c else 0)) else (if j < 151 then (if j = 136 then 0x80001981314667c8c2a9a054051e988524c else 0) else (if j = 151 then 0x800019b9a7925ac6964a9a61f7c65f5b9bd else 0)))) else (if j < 187 then (if j < 172 then (if j = 166 then 0x803feffd8f3363745e55549f3b59feaf52a else 0) else (if j < 186 then (if j = 172 then 0x80001d662d10ecd36a849c95d7023571e88 else 0) else (if j = 186 then 0x80001925d45ba5677a3c955666a67a6f273 else 0))) else (if j < 191 then (if j < 189 then (if j = 187 then 0x80001985736723482e4d9317e64e617527a else 0) else (if j = 189 then 0x80001a5d2848e718ae7fa2d3a5228987e4b else 0)) else (if j < 238 then (if j = 191 then 0x80001931125cabc886509ed4752e888ce3b else 0) else (if j = 238 then 0x803ff9c323795de156547389e975d5d91f8 else 0))))) else (if j < 514 then (if j < 286 then (if j < 250 then (if j = 241 then 0x803ff7fae160a3138a89708aa9a9f1cf9f9 else 0) else (if j < 265 then (if j = 250 then 0x803ffef97c3da805060e525d7b8e0da994a else 0) else (if j = 265 then 0x803ff56f358368e371f67389ca05e1cbdf8 else 0))) else (if j < 440 then (if j < 289 then (if j = 286 then 0x8000181e746be1b5765e8e26253a534f28b else 0) else (if j = 289 then 0x8000186667685de68a5e8c65e58e2d5568b else 0)) else (if j < 513 then (if j = 440 then 0x803ff6ccd3bfe0ea25df68e558bb1522a3c else 0) else (if j = 513 then 0x800017866f5c4f7a06c08f22a52f433fe1e else 0)))) else (if j < 594 then (if j < 585 then (if j < 584 then (if j = 514 then 0x800017ae6c604f6956d98ea29537384321b else 0) else (if j = 584 then 0x8004f53a5682c4cffdfe8260b5f6f758e25 else 0)) else (if j < 589 then (if j = 585 then 0x800015365d76037ef68286a0f53f4a4962d else 0) else (if j = 589 then 0x8000160a4178c60d6e9786e11553394ca29 else 0))) else (if j < 659 then (if j < 598 then (if j = 594 then 0x800016a65361513ac2b68ca1f52f4441a29 else 0) else (if j = 598 then 0x800017865d56d2e942e590a2352f443fa1f else 0)) else (if j < 660 then (if j = 659 then 0x800018d5b49423262e0993a039c6685657e else 0) else (if j = 660 then 0x800018c1f88be6a5bdd19160d9a66d5b56c else 0)))))) else (if j < 677 then (if j < 668 then (if j < 664 then (if j < 662 then (if j = 661 then 0x80001899b19766052e2295e039da7655d66 else 0) else (if j < 663 then (if j = 662 then 0x800019a5a09fe1358a03969fd9ee6055179 else 0) else (if j = 663 then 0x800018d99d9a20c5d64596dfd9d66055580 else 0))) else (if j < 666 then (if j < 665 then (if j = 664 then 0x8000195dc096e40571f295e039ca6b56d6e else 0) else (if j = 665 then 0x8000199deaa223454d9f8fe06a06615a16e else 0)) else (if j < 667 then (if j = 666 then 0x80001941f49da08591d89020b9e2555c973 else 0) else (if j = 667 then 0x8000196a199a2474e9a38f2129d2595fd62 else 0)))) else (if j < 673 then (if j < 670 then (if j < 669 then (if j = 668 then 0x8000189a0f9925c571af8c2139f25b5f568 else 0) else (if j = 669 then 0x800018c1aaa32394923e96201a166556965 else 0)) else (if j < 672 then (if j = 670 then 0x8000195e01a1e6e375d691215a163364d58 else 0) else (if j = 672 then 0x8038607fff341939a30e77ea97197e38f5b else 0))) else (if j < 675 then (if j < 674 then (if j = 673 then 0x8037f1dbff2b1c68bee67529a7156b3fb6c else 0) else (if j = 674 then 0x8038e007d250198946fe7769b709703d767 else 0)) else (if j < 676 then (if j = 675 then 0x80381007c551da592efe77aa66f96d3bb67 else 0) else (if j = 676 then 0x803730079a5e17a9b2ff7828a709903f34c else 0))))) else (if j < 685 then (if j < 680 then (if j < 678 then (if j = 677 then 0x803c4007e94497f9632772e926dd6f363aa else 0) else (if j < 679 then (if j = 678 then 0x803b322fff215c686b10702936e55b3a3b5 else 0) else (if j = 679 then 0x803b0007e24419194f237369d6d56c34fa5 else 0))) else (if j < 682 then (if j < 681 then (if j = 680 then 0x803ff10b7e4d971897716c28369d6131ffd else 0) else (if j = 681 then 0x803b4007736b99088b2871e896b9613cbad else 0)) else (if j < 683 then (if j = 682 then 0x803690073e7a593926f7776836f18143b52 else 0) else (if j = 683 then 0x80391007367f9738f716746776e17b42f77 else 0)))) else (if j < 715 then (if j < 687 then (if j < 686 then (if j = 685 then 0x803a7007247b17490b337267b6c17c3bb9e else 0) else (if j = 686 then 0x803a0006a1a158c82b4071a766a95f44b9d else 0)) else (if j < 710 then (if j = 687 then 0x8037f006c59a57e8df1774e706d97e46b66 else 0) else (if j = 710 then 0x803ffb8dc872d7f46af3cf9c87a15a705f4 else 0))) else (if j < 718 then (if j < 716 then (if j = 715 then 0x803ff1164aa61447b3a96966367d5e3c3ff else 0) else (if j = 716 then 0x803f011e968cd5385b866aa7c67d60347ff else 0)) else (if j < 762 then (if j = 718 then 0x803e24d95ea297c673d065a4b6995645fff else 0) else (if j = 762 then 0x803fb3ba888e63a73e4581e256b3ec0063f else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 47 oHint uHint (47+k)) 720 16 := by
  decide +kernel


theorem checked : Rows 47 48 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row047

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
