import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row080

private def oHint (j : Nat) : Nat := (if j < 290 then (if j < 268 then (if j < 203 then (if j < 195 then (if j = 115 then 0xc4e3dbfd80e28013e7028a5b812ebf66b87 else 0) else (if j < 202 then (if j = 195 then 0xcd12602f195c24048bff642c7a1eb406e6b else 0) else (if j = 202 then 0xb4517006b17be5f57f9777a45b52d0165f3 else 0))) else (if j < 266 then (if j = 203 then 0xaad57006a88963d6bb3f7f23ca829a291f8 else 0) else (if j < 267 then (if j = 266 then 0xcf933256fe4b6503a3ff58ef49d2af0ce69 else 0) else (if j = 267 then 0xd6d41386f547e34343ff51aff91ab40d6a2 else 0)))) else (if j < 286 then (if j < 269 then (if j = 268 then 0xcf519192e55ee5d35fff652b4a36e905a43 else 0) else (if j < 271 then (if j = 269 then 0xca50f1b6d94ee6a42bff5ee9caeaed05647 else 0) else (if j = 271 then 0xd594b1db034fa2e453ff5aad6976c10729c else 0))) else (if j < 288 then (if j < 287 then (if j = 286 then 0xb9534006b984650537917be5ca9ed317dec else 0) else (if j = 287 then 0xc9d0b02ec76ae5e48bf86c66cb230b00627 else 0)) else (if j < 289 then (if j = 288 then 0xbd943006db73e47567ad73289a6ab815616 else 0) else (if j = 289 then 0xac51d0067e8be5960b6f7f61abb6e01c9ba else 0))))) else (if j < 448 then (if j < 445 then (if j < 443 then (if j = 290 then 0xcc50c1aab25e2763b7ff6667db172101617 else 0) else (if j < 444 then (if j = 443 then 0x9a74f72cead7e02d909c8dcce833ff78d1c else 0) else (if j = 444 then 0x97365794dee29cfe685e9d4a17abff7f114 else 0))) else (if j < 446 then (if j = 445 then 0x9b3557d4d4dddc0da0ad900ce7bfff7dd1b else 0) else (if j < 447 then (if j = 446 then 0x9b3488109adfdd2dc8b48ccda7e7ff7bd1b else 0) else (if j = 447 then 0x95b566ed00e45e9d60898ccb0817ff7e92d else 0)))) else (if j < 503 then (if j < 456 then (if j = 448 then 0x93f61784c8ea1bfe307a944a582fff7f512 else 0) else (if j < 457 then (if j = 456 then 0x96f567d0d1eada1d58ad8a0bf7dbff8212a else 0) else (if j = 457 then 0x94f6a754efdf9bce1c90950a8873ff7e0ff else 0))) else (if j < 505 then (if j < 504 then (if j = 503 then 0x9e731790a8d7e05d0ce47d90085bff76d27 else 0) else (if j = 504 then 0x99f3c760c2e3de9cd0d07c8e4847ff7c537 else 0)) else (if j < 506 then (if j = 505 then 0x97f4e728cedadf6da4b4870d18d7ff7850c else 0) else (if j = 506 then 0x987546fcf8d61f3d54c0858d58ebff78109 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 635 then (if j < 372 then (if j < 206 then (if j < 104 then (if j < 85 then (if j < 84 then (if j = 83 then 0x800015ea485ea778de1366dbe8164e84e45 else 0) else (if j = 84 then 0x800015e1e76468d9921b621ae8126686e49 else 0)) else (if j < 86 then (if j = 85 then 0x800016b21d6567496dd1681ca7de5b83a39 else 0) else (if j = 86 then 0x800017921163e2590e126add17524985255 else 0))) else (if j < 110 then (if j < 106 then (if j = 104 then 0x80385821caf5177489ce5e1e8ffd5171d84 else 0) else (if j = 106 then 0x800014e5c7852b48de0058d7b80aa294e2c else 0)) else (if j < 172 then (if j = 110 then 0x800015e5de8426c8e1f34997c8968a99a49 else 0) else (if j = 172 then 0x80082b36a0006c45267943a9454e248c2a8 else 0)))) else (if j < 335 then (if j < 300 then (if j < 248 then (if j = 206 then 0x8039d649575e5f0ffdaf3817e7c1c1eea35 else 0) else (if j = 248 then 0x803ffdbc92b3e7d7a4ceacc169de97b116f else 0)) else (if j < 333 then (if j = 300 then 0x800096f1fe96001e8a536ba538e95aa75c3 else 0) else (if j = 333 then 0x80001765eb8cc61e062f6fa5b8cd45a55d1 else 0))) else (if j < 363 then (if j < 336 then (if j = 335 then 0x800347ca2285801e823b71e558a14fa51d0 else 0) else (if j = 336 then 0x800876ddfe92c01e666d6f649889779e9dd else 0)) else (if j < 366 then (if j = 363 then 0x8000155238746539f9d25e18f951df9ea4d else 0) else (if j < 368 then (if j = 366 then 0x8000175e0061629a59e7635608ddeea8e4a else 0) else (if j = 368 then 0x80001656016923aa1a065fd748edeba3e58 else 0)))))) else (if j < 452 then (if j < 376 then (if j < 374 then (if j < 373 then (if j = 372 then 0x803e94ee39941abffc8c79d427d6dc67e6f else 0) else (if j = 373 then 0x803ff4d61ba4d7cfa4b578d2d7c7086b254 else 0)) else (if j < 375 then (if j = 374 then 0x803a241a6b8998effcd878d47816c66e65a else 0) else (if j = 375 then 0x803ff5ba6a90d58f08c77152a7deff6d66d else 0))) else (if j < 442 then (if j < 428 then (if j = 376 then 0x8000167dff70a67979dc5d184935f39ea4d else 0) else (if j = 428 then 0x8000187271a2a6246d6b7be8181e6762598 else 0)) else (if j < 450 then (if j = 442 then 0x803cd46a52a3131ffcd67252d7f30672647 else 0) else (if j < 451 then (if j = 450 then 0x803ff52e6f9bd41f3cc36a12d84b1f6d24e else 0) else (if j = 451 then 0x803ff4fa15a8961dc13a74d2681f1c6e233 else 0))))) else (if j < 536 then (if j < 455 then (if j < 454 then (if j = 452 then 0x803ff5fa2c9a1a1de0d271148822ff68256 else 0) else (if j = 454 then 0x803ff5da6b98514cc5756e51581f1a73a47 else 0)) else (if j < 512 then (if j = 455 then 0x803ff5ce4ea6912bcda06b5228733372e1b else 0) else (if j = 512 then 0x8038f4ffc06b1fabf45d48bff7915460228 else 0))) else (if j < 541 then (if j < 537 then (if j = 536 then 0x803ff20a4ca81a683addab12d6de1468abf else 0) else (if j = 537 then 0x80001b16678e0d29e55169e7aa0512aed8e else 0)) else (if j < 633 then (if j = 541 then 0x800018fde395d7d9cd97702519913dab59b else 0) else (if j < 634 then (if j = 633 then 0x800016fa9d67d5983299371babc9749f27e else 0) else (if j = 634 then 0x8000184ec856d51742a037dbcc29679d675 else 0))))))) else (if j < 696 then (if j < 671 then (if j < 639 then (if j < 637 then (if j < 636 then (if j = 635 then 0x80001852955ad77772923a9c1bf16a9be77 else 0) else (if j = 636 then 0x8035e66e29473ff7a1365dd6d4c76b8ea3c else 0)) else (if j < 638 then (if j = 637 then 0x803716ce0251bff820fc5b964467928f640 else 0) else (if j = 638 then 0x8034a6922c45bff7cd255e16c55f5a8a639 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x8034c63a273ffff8214060d755534c8aa35 else 0) else (if j = 640 then 0x8036a6f9f2467ff8c904591634ff888be3c else 0)) else (if j < 642 then (if j = 641 then 0x80373649f849fff8ad225d96b49b7c8e63c else 0) else (if j < 645 then (if j = 642 then 0x8038470df33dbff80d505656b457979223f else 0) else (if j = 645 then 0x8036973e143b3ff7a9475916d4db808da3b else 0))))) else (if j < 691 then (if j < 689 then (if j < 688 then (if j = 671 then 0x803ff95988a6f03630f83d295c85d453e2d else 0) else (if j = 688 then 0x8000199a825e97c6ae723adcbc2d6a99e65 else 0)) else (if j < 690 then (if j = 689 then 0x80001822966614a7d684359bec11749ea72 else 0) else (if j = 690 then 0x8000167e867953a8729c319bbbcd75a2288 else 0))) else (if j < 693 then (if j < 692 then (if j = 691 then 0x8000170ad1661207caba305b5c2d64a1a8a else 0) else (if j = 692 then 0x800016e698778f68aeab2b1b4c2175a468a else 0)) else (if j < 694 then (if j = 693 then 0x800018ca6365d5a7c285365c1c0d749d671 else 0) else (if j < 695 then (if j = 694 then 0x8000197a4e6957d6da7839dd0c096d9a26b else 0) else (if j = 695 then 0x8000180e4f7bd497da7d331cbbed799ea75 else 0)))))) else (if j < 705 then (if j < 700 then (if j < 698 then (if j < 697 then (if j = 696 then 0x800017a69a6cd41786a2325c1c1d659f285 else 0) else (if j = 697 then 0x800017eaa95e12182eb1375b4c296c9d67b else 0)) else (if j < 699 then (if j = 698 then 0x80001a66624f96670e96399c0c51699a66c else 0) else (if j = 699 then 0x800018864b6a14f7c6a633dc2c016a9e685 else 0))) else (if j < 702 then (if j < 701 then (if j = 700 then 0x80001a4a2164d6471e8936dccc31749b268 else 0) else (if j = 701 then 0x80001b65dc65d956468b3e1d8bfd6996e67 else 0)) else (if j < 703 then (if j = 702 then 0x8000183a6a75129772aa2edc9c35669f287 else 0) else (if j < 704 then (if j = 703 then 0x800017be1583934852a22f5cbbc577a0e89 else 0) else (if j = 704 then 0x800019d6127555f6ea89355d7c11749ae6c else 0))))) else (if j < 745 then (if j < 707 then (if j < 706 then (if j = 705 then 0x800019d20d6c52e78eb8315c8c316e9da7e else 0) else (if j = 706 then 0x80001d797462d85596b43b9ddc2d6e95e61 else 0)) else (if j < 709 then (if j = 707 then 0x803675f627523ff7912f5f9654577a9163f else 0) else (if j = 709 then 0x80389609ec4ebff8693c5c1634079992e40 else 0))) else (if j < 747 then (if j < 746 then (if j = 745 then 0x800019f5b67d94575eb6325d9bdd749c67f else 0) else (if j = 746 then 0x800019b5958715d75eac355e7b717f9aa7c else 0)) else (if j < 748 then (if j = 747 then 0x80001e250a6596a622e1399dfbe57097272 else 0) else (if j < 749 then (if j = 748 then 0x80001d6d346ad865dac63ade8bcd7d95a63 else 0) else (if j = 749 then 0x80001bf14d7217f6babf3a5f1b458196a76 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 80 oHint uHint (80+k)) 688 15 := by
  decide +kernel


theorem checked : Rows 80 81 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row080

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
