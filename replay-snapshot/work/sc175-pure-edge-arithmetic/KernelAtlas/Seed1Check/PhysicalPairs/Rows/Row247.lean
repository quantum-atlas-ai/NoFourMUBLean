import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row247

private def oHint (j : Nat) : Nat := (if j < 698 then (if j < 604 then (if j < 599 then (if j < 492 then (if j < 401 then (if j = 400 then 0xa4912757ff2e7433f133283a26e75a52d66 else 0) else (if j = 401 then 0xa5d0c79bff23b4446d2d22fb474f524b174 else 0)) else (if j < 528 then (if j = 492 then 0xa28fcffdf835ad660cda6c981a476a92495 else 0) else (if j = 528 then 0x4b6e7ffcf68bcab44b1b76628718f274f79 else 0))) else (if j < 602 then (if j < 601 then (if j = 599 then 0x4def2ffd0a938684bb0f74a177bd0372763 else 0) else (if j = 601 then 0x49ed6ffce690cc8436ff77622784e97875d else 0)) else (if j < 603 then (if j = 602 then 0x4aad5ffd2d8f473463096e2117a50c78b66 else 0) else (if j = 603 then 0x472c7ffcf38d8aa4bafe73a137a8eb76777 else 0)))) else (if j < 692 then (if j < 606 then (if j < 605 then (if j = 604 then 0x4b6dbffd3694c69466f2735f9831087934a else 0) else (if j = 605 then 0x456a9ffce48d4fa3c6f86aa4e734e981754 else 0)) else (if j < 607 then (if j = 606 then 0x47aafffce6930c9446ef67e467acfc8033c else 0) else (if j = 607 then 0x432c9ffd1392cbf3e6e8741fa814d67cf6e else 0))) else (if j < 694 then (if j < 693 then (if j = 692 then 0x85093ffcca511a8bd15ce5d074a9c8d0d2c else 0) else (if j = 693 then 0x8248effc87579abc4d64f0ce7515acc9d3e else 0)) else (if j < 695 then (if j = 694 then 0x87881fec7b5bda4c7d5bffcdb4a9a7c1d4d else 0) else (if j < 697 then (if j = 695 then 0x8a88fffca4561b4c194efacfb3f5b7c5d4c else 0) else (if j = 697 then 0x86075ffcc4439a4cb165f24d2569bfd1108 else 0)))))) else (if j < 706 then (if j < 702 then (if j < 700 then (if j < 699 then (if j = 698 then 0x8b493ffc814e5b2c8978fb8d556dbbc0525 else 0) else (if j = 699 then 0x8e4b2ffc8f4cdccbdd7fea92a50dcfbd922 else 0)) else (if j < 701 then (if j = 700 then 0x908b3ffc84525cdbf16efc0fe485c6b9d41 else 0) else (if j = 701 then 0x918bcffc62559d4be97cf811b4d9c5b1942 else 0))) else (if j < 704 then (if j < 703 then (if j = 702 then 0x94894ffcbd4b1b0c3160ff4fb43dd2bf128 else 0) else (if j = 703 then 0x920baffcae47dd8bb172eed3b41dd1bed32 else 0)) else (if j < 705 then (if j = 704 then 0x950c0f70ba525cebcd62ffd0a409cab3d57 else 0) else (if j = 705 then 0x990cdffcb2405dfbb982f652348de2b6522 else 0)))) else (if j < 746 then (if j < 730 then (if j < 712 then (if j = 706 then 0x9b0e7ffc98485f1b6180fad2548ddea9145 else 0) else (if j = 712 then 0x3e597693ff311217e2895b63e770ed90352 else 0)) else (if j < 745 then (if j = 730 then 0xc0189ec6450074e052b5ad94f772c111b04 else 0) else (if j = 745 then 0x9c4d1ffcc53b5ebbcd73fd52c3fddbb3132 else 0))) else (if j < 748 then (if j < 747 then (if j = 746 then 0x9e4e2f2d003a5f4bf15fffd3a3a5d5acd4d else 0) else (if j = 747 then 0xa0100ffcec28e0bb7989f593a4c1eba792f else 0)) else (if j < 749 then (if j = 748 then 0x9f4fdf1d193420ab9163ffd22439dba5557 else 0) else (if j < 774 then (if j = 749 then 0xa2106e695e2720bc0d60ffd36431d6a3154 else 0) else (if j = 774 then 0x391ba81bff1ed2b68eb930abc7d1128bf52 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 372 then (if j < 280 then (if j < 272 then (if j < 268 then (if j < 267 then (if j = 266 then 0x80001e5e3544e094f1decd26840df642260 else 0) else (if j = 267 then 0x80001e7a0545a2148a06cee5b3edfd41a6a else 0)) else (if j < 269 then (if j = 268 then 0x80001e5e1a50e0b475e5cea6b3b9f643e65 else 0) else (if j < 271 then (if j = 269 then 0x80001e561c3d20d55df8cc66f3e1fa41267 else 0) else (if j = 271 then 0x80001cf1ed44e3c5762bbf25e4461047a66 else 0)))) else (if j < 277 then (if j < 274 then (if j = 272 then 0x80001879a5829bc51b2a3d6a79d24c65213 else 0) else (if j < 275 then (if j = 274 then 0x80001989a675aa0262e53b2c396a685f618 else 0) else (if j = 275 then 0x800018d9c07526f406c23c2c7966626220b else 0))) else (if j < 278 then (if j = 277 then 0x80001995b77267a44a8b40eb99666061a0a else 0) else (if j < 279 then (if j = 278 then 0x80001959916bb02282c5396cd95e765ba19 else 0) else (if j = 279 then 0x800019799c7f7562123134eb99ca7260e14 else 0))))) else (if j < 291 then (if j < 285 then (if j < 283 then (if j = 280 then 0x80001935bc802fe42df0392ad9de6065a08 else 0) else (if j = 283 then 0x800019b5c56d71827265396d791e7d5f20a else 0)) else (if j < 287 then (if j = 285 then 0x800019d98588fcf105da30ead9d28e60216 else 0) else (if j < 290 then (if j = 287 then 0x80001d05f94ee1c57215c226c40a0548263 else 0) else (if j = 290 then 0x80001f2a074721851db6d4a6b399f440666 else 0)))) else (if j < 312 then (if j < 309 then (if j = 291 then 0x80001a1577787632ba153b2a59c67b5de14 else 0) else (if j < 310 then (if j = 309 then 0x800018e5e16c6fe46a1d3a6d89326e62a00 else 0) else (if j = 310 then 0x80001905e774b6a4199b356d196279649fc else 0))) else (if j < 357 then (if j = 312 then 0x80001941b5837824296835ea5a0e6965e08 else 0) else (if j < 359 then (if j = 357 then 0x8000157e5e96a35849a218b66985f59618c else 0) else (if j = 359 then 0x8000158e3388ac48018123b39989fb95d8c else 0)))))) else (if j < 441 then (if j < 383 then (if j < 379 then (if j < 374 then (if j = 372 then 0x8000162e368b2eb5f5a91fb329ce099458a else 0) else (if j = 374 then 0x80001526638a6bc7459c1b35e9960095980 else 0)) else (if j < 380 then (if j = 379 then 0x803a690d245b9afffd8040b7433ddcd817a else 0) else (if j < 382 then (if j = 380 then 0x803b78f167459f2ffd5a41b69379d5d797a else 0) else (if j = 382 then 0x803b58a5615c9ebffd1c40371341d3d718b else 0)))) else (if j < 393 then (if j < 389 then (if j = 383 then 0x803e58719f44642ffcf73b38d31dc8ddd7a else 0) else (if j < 390 then (if j = 389 then 0x803a2895325ad8fffdb2453483b5d7db170 else 0) else (if j = 390 then 0x803ab8955b44601ffd7246b2c44dcad7d78 else 0))) else (if j < 394 then (if j = 393 then 0x803d381d5843244ffd5538f733cdc3e3d5f else 0) else (if j < 396 then (if j = 394 then 0x8039c8f91a555f0ffd68447463f9cdd5584 else 0) else (if j = 396 then 0x803aa8116e5a9cdffd5a457403c9cfd8d82 else 0))))) else (if j < 505 then (if j < 452 then (if j < 444 then (if j = 441 then 0x80001642098d60e7c63425f3694deb949a5 else 0) else (if j < 448 then (if j = 444 then 0x8000152a64c455278a115e5c5d218f6f62e else 0) else (if j = 448 then 0x8000145e46d152786e225c5c6d3d8770632 else 0))) else (if j < 456 then (if j = 452 then 0x80001716008666751a7524f2697dfd915ac else 0) else (if j < 457 then (if j = 456 then 0x8000158252bf92380e2e5d1d6c9d9671235 else 0) else (if j = 457 then 0x8000149e70c754672e3e5f9c5d1d896d238 else 0)))) else (if j < 570 then (if j < 562 then (if j = 505 then 0x8000147241b558a7e24f609e1c298c7323b else 0) else (if j < 563 then (if j = 562 then 0x80001bd9467be2562227a8d049f66755a20 else 0) else (if j = 563 then 0x80001a590685a647022a99d3f9ae6e55629 else 0))) else (if j < 572 then (if j = 570 then 0x800019fd1b8667b666399693f98a7a58228 else 0) else (if j < 573 then (if j = 572 then 0x80001a892f8464d6563d9b9339aa695862a else 0) else (if j = 573 then 0x80001b7d4f8aa335fdf6a4d14a166c5660f else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 247 oHint uHint (247+k)) 528 8 := by
  decide +kernel


theorem checked : Rows 247 248 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384))) (append_segment (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)) (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))))))

end Row247

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
