import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row046

private def oHint (j : Nat) : Nat := (if j < 474 then (if j < 467 then (if j < 386 then (if j < 384 then (if j = 108 then 0x443030d3d206fff7ade22e3d8abc74a29a5 else 0) else (if j < 385 then (if j = 384 then 0x9b46c8639f0061b2e76b3af7f8442c5f7bd else 0) else (if j = 385 then 0x9fc6a8bfb5006002b3663a39c81050527c1 else 0))) else (if j < 388 then (if j < 387 then (if j = 386 then 0xa24828139f005e844f5942b9680843537b2 else 0) else (if j = 387 then 0xa8c5988fb9005bd3df643afde7cc39477cf else 0)) else (if j < 466 then (if j = 388 then 0xa044a783e4005e63cb5c35f9a868384b3f2 else 0) else (if j = 466 then 0xab0788979e0060826b9040fac7842655fd6 else 0)))) else (if j < 470 then (if j < 468 then (if j = 467 then 0xa986b7ffd201608293763d7917cc3a4cbff else 0) else (if j < 469 then (if j = 468 then 0xabc56823c1099ec2837c39bb47a42f4cbff else 0) else (if j = 469 then 0xb185f873d703dcd2a37e3b7d67684c3ebff else 0))) else (if j < 472 then (if j < 471 then (if j = 470 then 0xadc99807ae005e73cb6d4879d78453497cd else 0) else (if j = 471 then 0xb5089853a0005bd41b7c477e37383444bce else 0)) else (if j < 473 then (if j = 472 then 0xaa05777bf50c9b33e347383b27f87637bff else 0) else (if j = 473 then 0xab06374bc9031ee383833e3a07d019507ff else 0))))) else (if j < 611 then (if j < 507 then (if j < 475 then (if j = 474 then 0xb685e7e7cd08da3413643e3f375c3f38fff else 0) else (if j < 476 then (if j = 475 then 0xb787d753c2025cb4038b453cf7442243bff else 0) else (if j = 476 then 0xb5c8f7abb5109de2ff79453a472451457ff else 0))) else (if j < 609 then (if j < 608 then (if j = 507 then 0xd5995a8d7ffc03b2971cd39c3ec4110071e else 0) else (if j = 608 then 0x68add5e8da8d3ff855736ea48d3e5b2b990 else 0)) else (if j < 610 then (if j = 609 then 0x672d564cb18d7ff8c5656e253d06542d593 else 0) else (if j = 610 then 0x63ae5664ea95fff7e53b6fa2ddbe6d2bd74 else 0)))) else (if j < 615 then (if j < 613 then (if j < 612 then (if j = 611 then 0x66ae2634e38ebff86d4a70642d6a5d2a186 else 0) else (if j = 612 then 0x68adc61cfd8a7ff7f5646fe44d86472c58f else 0)) else (if j < 614 then (if j = 613 then 0x61ee46b50799fff7591b6ce2ee2a562d176 else 0) else (if j = 614 then 0x632e86a90699bff7b1096de3bdf6532a97d else 0))) else (if j < 617 then (if j < 616 then (if j = 615 then 0x602f26b0eda2fff7d0f56b639e027227574 else 0) else (if j = 616 then 0x656e4658de95fff83d3469a52d7a5529d96 else 0)) else (if j < 618 then (if j = 617 then 0x60ade6b4b695fff8214d6be39d76722e578 else 0) else (if j = 618 then 0x5331071d0cb2bee5ed0461e31ffe651f552 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 513 then (if j < 321 then (if j < 189 then (if j < 144 then (if j < 142 then (if j < 140 then (if j = 136 then 0x80001951364e2768ea8ea0da751e4489e21 else 0) else (if j = 140 then 0x8000197aa27bd609d53a9be866720281d6a else 0)) else (if j < 143 then (if j = 142 then 0x800019bdec935b35da2c9a2697c60868995 else 0) else (if j = 143 then 0x80001961db8c9c463647996657862466598 else 0))) else (if j < 151 then (if j < 146 then (if j = 144 then 0x800019e2597b543951ae9da6b729ed86552 else 0) else (if j = 146 then 0x8000199a5a881588dd929c26e74de884159 else 0)) else (if j < 166 then (if j = 151 then 0x80001a1dc79058d6ba339f65a7be0b6bd81 else 0) else (if j < 172 then (if j = 166 then 0x803fffd9383ea4b43e7b58249be1de9c50d else 0) else (if j = 172 then 0x80001e163a0aeb53b668a05c164ddb7f263 else 0))))) else (if j < 286 then (if j < 196 then (if j < 191 then (if j = 189 then 0x80001a392c4fa6b8e265a35a1516388c222 else 0) else (if j = 191 then 0x800019191662ab58aa3a9fdab52a3691211 else 0)) else (if j < 205 then (if j = 196 then 0x800019de079557b6e1f49ca6781df86c17a else 0) else (if j < 250 then (if j = 205 then 0x80001a5e038dd5c73204a0e5f7fdf570969 else 0) else (if j = 250 then 0x803ffeb92548a964fa3655a31c15ec95d2c else 0)))) else (if j < 316 then (if j < 289 then (if j = 286 then 0x8000186e866b61355e488eaa54ca015b67e else 0) else (if j = 289 then 0x800018ba7866dd667a4a8ce9f521dd60a82 else 0)) else (if j < 317 then (if j = 316 then 0x8000194ebb921e19506f9469e974f256e58 else 0) else (if j < 320 then (if j = 317 then 0x80001892c0975bca9059922a397cff5365d else 0) else (if j = 320 then 0x800018c6bb8b1c08acf793ea09590a54255 else 0)))))) else (if j < 349 then (if j < 326 then (if j < 323 then (if j < 322 then (if j = 321 then 0x80001a1a6d929e75e95a9967f9851854a44 else 0) else (if j = 322 then 0x800019866e985be6b15f976859912351249 else 0)) else (if j < 324 then (if j = 323 then 0x800019ce9b9919b870d19869598d0750254 else 0) else (if j < 325 then (if j = 324 then 0x80001816a1961929ecf09229c96d1b50e58 else 0) else (if j = 325 then 0x800019b69d9316b6fd7b992959711c4e64c else 0)))) else (if j < 328 then (if j < 327 then (if j = 326 then 0x80001aae599b99a411ea9de6e9c52d4ee3a else 0) else (if j = 327 then 0x800019b2499f574631c899a779b9364d643 else 0)) else (if j < 330 then (if j = 328 then 0x800019a28b9f53a82547992929a11e4ae4f else 0) else (if j < 331 then (if j = 330 then 0x80001726d59b116d0c9a8eea99791150263 else 0) else (if j = 331 then 0x80001a96579e55a575cd9f2779bd2a4b241 else 0))))) else (if j < 418 then (if j < 358 then (if j < 352 then (if j = 349 then 0x800f44ae888b8e0ffd3d66a2590947ada02 else 0) else (if j = 352 then 0x800c8436888852fffd196522c90535b0e03 else 0)) else (if j < 416 then (if j = 358 then 0x800013d6a47c10df559358250904dac5e15 else 0) else (if j < 417 then (if j = 416 then 0x800019da5e9756c5161a9aa6f999404fa3e else 0) else (if j = 417 then 0x8000195e849c523699e798e8a995364b646 else 0)))) else (if j < 440 then (if j < 419 then (if j = 418 then 0x80001886a390d2b9317e91a8c9492b51a65 else 0) else (if j = 419 then 0x800018f65d9c93f815aa9667f985394e64f else 0)) else (if j < 442 then (if j = 440 then 0x803ff6ecc6ba623a2de55fe5b83b0134a43 else 0) else (if j < 510 then (if j = 442 then 0x800014b267824ead721f5c2518d4ecc2210 else 0) else (if j = 510 then 0x800019817072196cc1a6c36be4e1ed61d86 else 0))))))) else (if j < 598 then (if j < 569 then (if j < 563 then (if j < 516 then (if j < 514 then (if j = 513 then 0x800017e2805a111916c89667b536eb451e9 else 0) else (if j = 514 then 0x800017f6815dd0b88edb96679536e5481e5 else 0)) else (if j < 562 then (if j = 516 then 0x8000184a874cdbc796929968255edf3f9eb else 0) else (if j = 562 then 0x80367ffdb072945629b5e2a146ddfa5255e else 0))) else (if j < 565 then (if j < 564 then (if j = 563 then 0x80372ffd627a5666e595ea6126adfd50555 else 0) else (if j = 564 then 0x80369ffd8f6cd7d62db5e86136e9f64e15d else 0)) else (if j < 567 then (if j = 565 then 0x80375ffd8f7f97d6196ee9e0a6c5f84f95f else 0) else (if j < 568 then (if j = 567 then 0x80361ffdc17dd2e60596dee0d6d6095156a else 0) else (if j = 568 then 0x80379ffd998ad6f5f94eeba016c2054d55e else 0))))) else (if j < 574 then (if j < 571 then (if j < 570 then (if j = 569 then 0x80369ffd90819376918ee5e0b6be0c4fd5b else 0) else (if j = 570 then 0x8037effd8e7ad965ad84ee2116cddc53554 else 0)) else (if j < 572 then (if j = 571 then 0x8037effd7c8b1686555beda076a5f852553 else 0) else (if j < 573 then (if j = 572 then 0x80373ffd9a7814d621b0e96146d1ef5394e else 0) else (if j = 573 then 0x8037bffdb2875625a165e7a0c6c1ed5515b else 0)))) else (if j < 585 then (if j < 584 then (if j = 574 then 0x8036fffdbf7bd6c5598ee5e046f1f552163 else 0) else (if j = 584 then 0x8000157e6c7e829f8e2a8b26958ac8545fc else 0)) else (if j < 589 then (if j = 585 then 0x800015e26772854d7aa08ea6b53aeb4d5f9 else 0) else (if j < 594 then (if j = 589 then 0x800016825175877c42ac8ea6854ae050df5 else 0) else (if j = 594 then 0x8000171e625f12c9c2bc9366b53eef471f8 else 0)))))) else (if j < 668 then (if j < 663 then (if j < 660 then (if j < 659 then (if j = 598 then 0x800017ce7354d4287ee397e72536ef451e8 else 0) else (if j = 659 then 0x800018c9c992e335fe0791a4ca06255bd56 else 0)) else (if j < 661 then (if j = 660 then 0x800018b20e8a66a58dd08f6549e22c60d43 else 0) else (if j < 662 then (if j = 661 then 0x80001889c695e604f6249464da22325b13b else 0) else (if j = 662 then 0x8000199db59ea0f5520494a49a321a5a550 else 0)))) else (if j < 665 then (if j < 664 then (if j = 663 then 0x800018d5b19960d596439524aa261a5a554 else 0) else (if j = 664 then 0x80001955d695a3e539f39424da0a285c544 else 0)) else (if j < 666 then (if j = 665 then 0x8000199601a062e525a08da4fa421f5f947 else 0) else (if j < 667 then (if j = 666 then 0x8000193e0b9ca0655dd68de55a26126214b else 0) else (if j = 667 then 0x800019662f98a424b9a48ce51a122164d3d else 0))))) else (if j < 678 then (if j < 672 then (if j < 669 then (if j = 668 then 0x8000188a2597a59549af89e51a2e2463d45 else 0) else (if j = 669 then 0x800018b9bea223844e4094a4ba66225b53a else 0)) else (if j < 674 then (if j = 672 then 0x8036b07fff389a89aee47b6c6709314b333 else 0) else (if j < 676 then (if j = 674 then 0x80372007d253daf962d17aebc6f9214f73c else 0) else (if j = 676 then 0x803590079d60d8f9bed87b2ab6f94550726 else 0)))) else (if j < 682 then (if j < 681 then (if j = 678 then 0x8038422fff27dde896d2752bd6cd0a4ef77 else 0) else (if j = 681 then 0x8038e007776f9aa8b2f0762b66a10950b79 else 0)) else (if j < 685 then (if j = 682 then 0x80351007447cda6936ce7a2a66e13554b2d else 0) else (if j < 762 then (if j = 685 then 0x80385007297e58d9230375eaa6a5234f36f else 0) else (if j = 762 then 0x803ff38e6b9363470a6d826836b77f05e2e else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 46 oHint uHint (46+k)) 736 1 := by
  decide +kernel


theorem checked : Rows 46 47 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row046

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
