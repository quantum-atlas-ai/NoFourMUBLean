import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row175

private def oHint (j : Nat) : Nat := (if j < 679 then (if j < 503 then (if j < 443 then (if j < 424 then (if j = 423 then 0xc2524923ff55ae9248e4796606cb81351ac else 0) else (if j < 425 then (if j = 424 then 0xc21298abff54ee9215117567b6a39735196 else 0) else (if j = 425 then 0xc39448fbff50ad62ecec72a3778b8c329be else 0))) else (if j < 445 then (if j < 444 then (if j = 443 then 0xc7da2ffde46227a61c898e519a1b747dcc3 else 0) else (if j = 444 then 0xc499bffdfd642785b881915279c7557c8e2 else 0)) else (if j < 447 then (if j = 445 then 0xc65a1ffdf56225f5a4b092524a0355804c3 else 0) else (if j = 447 then 0xc79b5ffdf85ea7962c7f8d51da435e7d0d3 else 0)))) else (if j < 675 then (if j < 673 then (if j < 672 then (if j = 503 then 0xc65a2ffdca5da76634b698d259ab7378cbe else 0) else (if j = 672 then 0x58b0dffcfc461bcb2972d8191355cbc714e else 0)) else (if j < 674 then (if j = 673 then 0x54b01ffccc519b1b397cef9a320dbfb9172 else 0) else (if j = 674 then 0x51713ffd12499a1b4562e858e239d1c2d61 else 0))) else (if j < 677 then (if j < 676 then (if j = 675 then 0x522f8ffce64d9bcb1d6ddd9a72b1b1c4170 else 0) else (if j = 676 then 0x55b05ffd193d1bdb2d76d59b02f1dbc7d3f else 0)) else (if j < 678 then (if j = 677 then 0x55ef9ffd0341db7b1188e7dbc221e0b8556 else 0) else (if j = 678 then 0x5a6d5ffcaf509dca959de39e623dcead174 else 0))))) else (if j < 687 then (if j < 683 then (if j < 681 then (if j < 680 then (if j = 679 then 0x57ae0ffcd645dd7ae191dadd42adc6b9564 else 0) else (if j = 680 then 0x5aecfffcf23d5dca89a7de1f1259e5acd60 else 0)) else (if j < 682 then (if j = 681 then 0x502e5ffcef489beb057fec9d318dc7b5574 else 0) else (if j = 682 then 0x4f2f0ffd0743dbeb256fdb1c5259bfc5160 else 0))) else (if j < 685 then (if j < 684 then (if j = 683 then 0x4d301ffd243d9aab6d6beb1c2175ddc0151 else 0) else (if j = 684 then 0x61aabffcc842e0a9edb5ce611315e0a5573 else 0)) else (if j < 686 then (if j = 685 then 0x53edcffcfc3a1d3b1190db9e7249d0bad56 else 0) else (if j = 686 then 0x48addffcff441c3b5167eb5eb115b8bbd74 else 0)))) else (if j < 716 then (if j < 714 then (if j < 713 then (if j = 687 then 0x49ef7ffd213a1b9b9962e01e1185cfc9144 else 0) else (if j = 713 then 0x586b5ffcf2401eaa39a2e12081fddaa617b else 0)) else (if j < 715 then (if j = 714 then 0x64291ffcdb3c62c979b6c8620351e79ed7f else 0) else (if j = 715 then 0x50ad8ffd1230dcfb5990e7604151e3b554b else 0))) else (if j < 718 then (if j < 717 then (if j = 716 then 0x53ebdffcee399eaad19bdd9ff201cfb2969 else 0) else (if j = 717 then 0x4dabeffcf33d1e6b117be7a1013dbeb1577 else 0)) else (if j < 723 then (if j = 718 then 0x586acffd082d9feaa1a7d9218241dba956a else 0) else (if j = 723 then 0x53ea6ffcfe32a10acd81e0a2b199cda8975 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 532 then (if j < 340 then (if j < 220 then (if j < 208 then (if j < 204 then (if j < 201 then (if j = 200 then 0x80001a15655e69d64a69ee98c0da8558693 else 0) else (if j = 201 then 0x80001a21bf522586ee5dea17e1b66d58297 else 0)) else (if j < 205 then (if j = 204 then 0x80001a45684f6577ae89e8d9912e795aa8c else 0) else (if j = 205 then 0x80001aad8c5fe3f6fe48ee18615e685c289 else 0))) else (if j < 212 then (if j < 210 then (if j = 208 then 0x80001ba9f64fa3c58247c6aa11f21c4768c else 0) else (if j = 210 then 0x80001c2a105ee0153a1bc8ac11ae0949281 else 0)) else (if j < 217 then (if j = 212 then 0x80001c8deb55a2c5920ccd2b21a21545a84 else 0) else (if j = 217 then 0x800018362d42273aa9a3bf61b356478c999 else 0)))) else (if j < 226 then (if j < 223 then (if j < 222 then (if j = 220 then 0x8000187eaa4ca5795d57c86362ca3687da0 else 0) else (if j = 222 then 0x800017c69730ea8a9d67c9e551fa5789989 else 0)) else (if j < 224 then (if j = 223 then 0x8000188e7d2d674acd85c863a28e458e583 else 0) else (if j = 224 then 0x800018925e43e2ba49b4c1a1938e328d196 else 0))) else (if j < 238 then (if j < 228 then (if j = 226 then 0x8000182ecb3a6699f55aca65922a3f8ad89 else 0) else (if j = 228 then 0x8000185a7a40a699d191c322f3224588595 else 0)) else (if j < 241 then (if j = 238 then 0x80001a4efa78d485e5cf69a7ab41649d539 else 0) else (if j < 339 then (if j = 241 then 0x800017c277549f49021180e47a1d849b144 else 0) else (if j = 339 then 0x8032d9c6cf5393488a10e7ee3005a469e2b else 0)))))) else (if j < 369 then (if j < 361 then (if j < 344 then (if j < 342 then (if j = 340 then 0x8032ca1b0b541128b9d1e8ee4005ad66e2a else 0) else (if j = 342 then 0x803519b6d933d5f98e1aecaea0058468e32 else 0)) else (if j < 346 then (if j = 344 then 0x80337a5ec14b51f969f5e66f4005a166e30 else 0) else (if j = 346 then 0x8034a9eee74550494e24e9aee0059f67e25 else 0))) else (if j < 364 then (if j < 362 then (if j = 361 then 0x800017a953911e28ee62995a343e5285a7d else 0) else (if j = 362 then 0x80001631439de498d23da399c39a6082682 else 0)) else (if j < 365 then (if j = 364 then 0x8000176d0b9de3e7e66fa95a034a5e7ee8d else 0) else (if j < 367 then (if j = 365 then 0x80001665639464482a66a398e3da5c8068c else 0) else (if j = 367 then 0x800017893a8fe3f83e58a39a339a6081e7d else 0))))) else (if j < 378 then (if j < 371 then (if j < 370 then (if j = 369 then 0x80001749028f23788a98a118b3ca5883e94 else 0) else (if j = 370 then 0x8000176492a16797baadad9912ee617e6a0 else 0)) else (if j < 377 then (if j = 371 then 0x80001594d0aa29e84e73aed862f6687e69c else 0) else (if j = 377 then 0x8000170d1898a8473675aad9b3226b7da8d else 0))) else (if j < 416 then (if j < 397 then (if j = 378 then 0x800015452d982768c67b919a64026d87686 else 0) else (if j = 397 then 0x803a78fddd359d2fdd478d001c2185d55e6 else 0)) else (if j < 510 then (if j = 416 then 0x8000165a049520b3b71b619b6bc9b98f5e2 else 0) else (if j < 520 then (if j = 510 then 0x803ff5f52e5cd7fbe776321b3bf16d7674b else 0) else (if j = 520 then 0x800501cbff941fd9d4d9647786664c6ed52 else 0))))))) else (if j < 554 then (if j < 542 then (if j < 538 then (if j < 536 then (if j < 533 then (if j = 532 then 0x800014b77989a1f80d15f18d777e5d4e9df else 0) else (if j = 533 then 0x800013d3a97f1fa92926ea8eb7be5b529c8 else 0)) else (if j < 537 then (if j = 536 then 0x80001766d59f1d66097edf8f1856624f5d5 else 0) else (if j = 537 then 0x80033e890f871c951623ffc957ce3d4422b else 0))) else (if j < 540 then (if j < 539 then (if j = 538 then 0x80001de5017de0a52a39fc0907d24842a37 else 0) else (if j = 539 then 0x8000be2cfb8adfe52607ffc997da4641624 else 0)) else (if j < 541 then (if j = 540 then 0x80005e05328d1ef49a03ffc8f7e24443e25 else 0) else (if j = 541 then 0x80001d28d882a235f633f20ac7fa4743636 else 0)))) else (if j < 546 then (if j < 544 then (if j < 543 then (if j = 542 then 0x80001c8d1f88e385460fee4ac80a4d47a2a else 0) else (if j = 543 then 0x8000157b067b6338a556e24e37de59575db else 0)) else (if j < 545 then (if j = 544 then 0x8000151b2382e458a91fda0f882267565cb else 0) else (if j = 545 then 0x80001566b88b6547b583dd4ee7e654581e5 else 0))) else (if j < 549 then (if j < 547 then (if j = 546 then 0x800015ff91889ff83cc3f64c777e5c4b1eb else 0) else (if j = 547 then 0x8000163f368f5fd73537f80c1762504c9f9 else 0)) else (if j < 550 then (if j = 549 then 0x8000153b139922271556ed8dc79e4d4f5f1 else 0) else (if j < 551 then (if j = 550 then 0x80001547398b1e582160ed0df7a24b521e5 else 0) else (if j = 551 then 0x8000173b5c8c5997a525fdcb77524b4a1fe else 0)))))) else (if j < 741 then (if j < 558 then (if j < 556 then (if j < 555 then (if j = 554 then 0x80001d791a869fe56217fc48a7f24444232 else 0) else (if j = 555 then 0x80001d1d41915fc539e7fa0948024246626 else 0)) else (if j < 557 then (if j = 556 then 0x80001c49067fe445fe24ea0ae8124f47636 else 0) else (if j = 557 then 0x80001c454185a075aa25ea8b480a3e4aa34 else 0))) else (if j < 566 then (if j < 561 then (if j = 558 then 0x80001bf54c90227575f1e9cb7822454b625 else 0) else (if j = 561 then 0x80001ce0fc8a21261a0af2ca780e4345230 else 0)) else (if j < 670 then (if j = 566 then 0x80001a456f7ca3e761fb94a5f70e63551d3 else 0) else (if j < 671 then (if j = 670 then 0x80377c0e66855d72a200ffcc2731eb51a3e else 0) else (if j = 671 then 0x803a0b667769a872c9d0ffc94845d54f244 else 0))))) else (if j < 753 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff79156be3e91f16841c16fdf2f7fdbc else 0) else (if j = 742 then 0x803ff7c51aaabd829dca49832f0752781b2 else 0)) else (if j < 744 then (if j = 743 then 0x803df8216dbdbcc330fc3d02ffff177f9c8 else 0) else (if j = 744 then 0x803ff87d30b0fe1061f14081cfd3397fdb1 else 0))) else (if j < 760 then (if j < 754 then (if j = 753 then 0x803ff681cebc7e759c5443429f933a79dca else 0) else (if j = 754 then 0x803ff49a11b9fd25e49b4bc0ef8b4279dbd else 0)) else (if j < 761 then (if j = 760 then 0x803ff57dfea7fd6774554fc3fe935d719c1 else 0) else (if j < 774 then (if j = 761 then 0x803f55e22bb9fd76840144c13fe72d7adcf else 0) else (if j = 774 then 0x800014b9ffafd9dbd98990de988d8ea3d9c else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 175 oHint uHint (175+k)) 592 16 := by
  decide +kernel


theorem checked : Rows 175 176 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row175

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
