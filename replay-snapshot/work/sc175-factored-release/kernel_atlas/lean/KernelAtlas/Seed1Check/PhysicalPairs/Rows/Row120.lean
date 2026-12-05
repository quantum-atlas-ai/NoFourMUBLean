import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row120

private def oHint (j : Nat) : Nat := (if j < 436 then (if j < 410 then (if j < 406 then (if j < 404 then (if j = 403 then 0x4dece81daee02b8560c5411c8aafff3819e else 0) else (if j < 405 then (if j = 404 then 0x4e6e2809bfe66c2518a93a9dca73ff37db1 else 0) else (if j = 405 then 0x482d1861a1e469c5b4ba3d1c5b07ff325af else 0))) else (if j < 408 then (if j < 407 then (if j = 406 then 0x482e4875a5eaabe5149f339e1affff321bb else 0) else (if j = 407 then 0x4a2d287d94e3ec8530b839dd7b27ff3319f else 0)) else (if j < 409 then (if j = 408 then 0x472bd8cd7ee1aa0588d43f5bcb73ff32594 else 0) else (if j = 409 then 0x4becc8219feaa93564d13e1e8a9fff315a7 else 0)))) else (if j < 413 then (if j < 411 then (if j = 410 then 0x4c2e4801b4f12a251caf35a01a63ff309c0 else 0) else (if j < 412 then (if j = 411 then 0x45ac689d7feea8657ccc391e5b2fff2c5ac else 0) else (if j = 412 then 0x456b48957ee9e655f8e0419c9b37ff2d1a1 else 0))) else (if j < 415 then (if j < 414 then (if j = 413 then 0x3fab393555ebe735e8d23a5c0befff2a99f else 0) else (if j = 414 then 0x47ebd85180e7a915dcd33e9dab1bff2d5a2 else 0)) else (if j < 428 then (if j = 415 then 0x49edc8099bebec9544a933dffacfff2d1bb else 0) else (if j = 428 then 0x2fe6eb74b617fb143358a59173f7a6007a5 else 0))))) else (if j < 663 then (if j < 659 then (if j < 440 then (if j = 436 then 0x2e65cb70672a78545380a550c417a3007ac else 0) else (if j < 541 then (if j = 440 then 0x2ee23b28863136247b71a190e423a1007b8 else 0) else (if j = 541 then 0xb16b0b380162f27642fcc572a662b55f00c else 0))) else (if j < 661 then (if j < 660 then (if j = 659 then 0x5151478bab6e4d359a7b3eea6791c6293ff else 0) else (if j = 660 then 0x5910384fa55f4ea5ae703eed6739b127bff else 0)) else (if j < 662 then (if j = 661 then 0x5c50380b7f6c8d952aa4412b96e1ae337ff else 0) else (if j = 662 then 0x49519783d172cbd4ce8e35291831d928fff else 0)))) else (if j < 667 then (if j < 665 then (if j < 664 then (if j = 663 then 0x4f917763ac754b64fead3c28e7b5c4303ff else 0) else (if j = 664 then 0x515117f3b669cd950e8739eb27bdc1297ff else 0)) else (if j < 666 then (if j = 665 then 0x4d4fb7d3d56b4c456e6233ab77e5e5223ff else 0) else (if j = 666 then 0x4b5027c7d26bcaf5368d326b7825da22bff else 0))) else (if j < 669 then (if j < 668 then (if j = 667 then 0x510fa847cc614d25227e32ad47e5cc227ff else 0) else (if j = 668 then 0x57cf0803aa668d55d26c3aed373dc925fff else 0)) else (if j < 670 then (if j = 669 then 0x585007c78a750be496c93be9e729bc373ff else 0) else (if j = 670 then 0x50500787837d4e835ae32eaa47f1d82f3ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 385 then (if j < 160 then (if j < 147 then (if j < 140 then (if j < 130 then (if j < 129 then (if j = 128 then 0x8000188a757eda996d698be7f78a24615cc else 0) else (if j = 129 then 0x8000182a6c925c38a9548be807a621641ba else 0)) else (if j < 136 then (if j = 130 then 0x8000181247869b884dce8ce917c21e5d5bd else 0) else (if j < 139 then (if j = 136 then 0x8000165a5e7993ea365b9e2b5a8d2d579aa else 0) else (if j = 139 then 0x800014627948a57a5a5c5d6bd4f279901dc else 0)))) else (if j < 144 then (if j < 141 then (if j = 140 then 0x800015329e55e4a9ba025f2b955e638c1e3 else 0) else (if j = 141 then 0x800013d2825f6729ba2760ab4512678d1ed else 0)) else (if j < 145 then (if j = 144 then 0x800015f2634d61796a7860ead566658f5d5 else 0) else (if j < 146 then (if j = 145 then 0x8000168e3f4663784abc61aaa5666a901cd else 0) else (if j = 146 then 0x800015826d61a318e242642a657e568c5e6 else 0))))) else (if j < 155 then (if j < 152 then (if j < 148 then (if j = 147 then 0x8000156e2a5825794a7163ea755a688d5d9 else 0) else (if j = 148 then 0x800014e6725427c8a65e602b55226d8d9e2 else 0)) else (if j < 153 then (if j = 152 then 0x800018ee4d8bdb17f59b9168c7d2185c9b4 else 0) else (if j < 154 then (if j = 153 then 0x800018b6679a5836b9d491aab831f554dbd else 0) else (if j = 154 then 0x800019aa5c8f9606021c96ebb84de44d1c3 else 0)))) else (if j < 157 then (if j < 156 then (if j = 155 then 0x8000191e2e99daf641e5956a282e045719f else 0) else (if j = 156 then 0x80001a5a1a8b55444abc9bad38a5d6449b1 else 0)) else (if j < 158 then (if j = 157 then 0x800019ce298258057e7b976bf849ea4c9b9 else 0) else (if j < 159 then (if j = 158 then 0x800018b61890dbc6d6079229d80a13589a6 else 0) else (if j = 159 then 0x8000194a4a7cd8b752108e6987ba0456de5 else 0)))))) else (if j < 274 then (if j < 189 then (if j < 162 then (if j < 161 then (if j = 160 then 0x800018de7489982719e6906af7f5f3551d0 else 0) else (if j = 161 then 0x8000195a388b5be669ec95aa27ea05591a8 else 0)) else (if j < 163 then (if j = 162 then 0x800019463d91d8454255956c5859e64d9b6 else 0) else (if j < 164 then (if j = 163 then 0x80001935fd931b054e6794ab1841fe52da6 else 0) else (if j = 164 then 0x800019ca2c94d9c5162f976ae825ee52db4 else 0)))) else (if j < 229 then (if j < 191 then (if j = 189 then 0x800017f26c7c13a94e1ba0ab6a2d4f5619d else 0) else (if j = 191 then 0x8000164a318cd809f20c9e2a5a99315dd9c else 0)) else (if j < 272 then (if j = 229 then 0x80001cb679565cd86d1d8de045ce97a5923 else 0) else (if j < 273 then (if j = 272 then 0x8000188d61a304bc16a4b19b8a84f07ae0f else 0) else (if j = 273 then 0x8003b7b1ae9dc01dd280a9dbda2d1878620 else 0))))) else (if j < 282 then (if j < 277 then (if j < 276 then (if j = 274 then 0x800019b5749812c88677af5c0a0122829df else 0) else (if j = 276 then 0x8000185572a3040cf274b05b8a70f47c60f else 0)) else (if j < 279 then (if j = 277 then 0x8000199d83964d1a4e5db11b29f912825f7 else 0) else (if j < 280 then (if j = 279 then 0x800019a5879a5bf76a14aa9d39cd43871ba else 0) else (if j = 280 then 0x800019498f9b14898e0eac5c7a052b839d6 else 0)))) else (if j < 291 then (if j < 284 then (if j = 282 then 0x80001a0174969c468e4fabdd19a94587db9 else 0) else (if j < 285 then (if j = 284 then 0x800019b9979c228695c5a75e1985608c19b else 0) else (if j = 285 then 0x80001a199aa064c565c1a69dc93d759098e else 0))) else (if j < 312 then (if j = 291 then 0x80001a496d969c27860aae1c698d398bdbf else 0) else (if j < 384 then (if j = 312 then 0x800019859e9a9d4851b5a85d19a94889dbe else 0) else (if j = 384 then 0x80001621268aecc8524662d4bb0e2f89215 else 0))))))) else (if j < 515 then (if j < 471 then (if j < 466 then (if j < 387 then (if j < 386 then (if j = 385 then 0x800016c96b8da6a7f64565d6ead63184606 else 0) else (if j = 386 then 0x800015756e8ce749264664d52af23b86e0a else 0)) else (if j < 388 then (if j = 387 then 0x800016298b982488c61365d67ad63c859fc else 0) else (if j < 421 then (if j = 388 then 0x8000158d0890a98a1a3860546b322f8921d else 0) else (if j = 421 then 0x8000194d298d0659ab8b96d868fd486baf5 else 0)))) else (if j < 468 then (if j < 467 then (if j = 466 then 0x800015c97795e6b7867464158af64485605 else 0) else (if j = 467 then 0x800015b91994a6c90a7b6054eb2a368661a else 0)) else (if j < 469 then (if j = 468 then 0x8000159d1c9fa818e2465f148b3a3b88a13 else 0) else (if j < 470 then (if j = 469 then 0x80001625789ce1288a5a63969aee4183e00 else 0) else (if j = 470 then 0x800015558c91e1c8da8964d5daea4783a06 else 0))))) else (if j < 510 then (if j < 473 then (if j < 472 then (if j = 471 then 0x80001511b19da168b6556595dad65184df7 else 0) else (if j = 472 then 0x800015b52e9c62da623360957b2e358660f else 0)) else (if j < 474 then (if j = 473 then 0x800014191c99a9b9e6685d92bb3e438b224 else 0) else (if j < 476 then (if j = 474 then 0x800014e16da7e2b9e21c60d4eb224a87a01 else 0) else (if j = 476 then 0x800014a93fa4e3492a8b5c13db224d88a1f else 0)))) else (if j < 512 then (if j < 511 then (if j = 510 then 0x803ffc8cc3a112aa81cfbb6276b69b3d1b0 else 0) else (if j = 511 then 0x80001896815923ad1877b36986de617c498 else 0)) else (if j < 513 then (if j = 512 then 0x8000181e9953e2fecc32b56aa6e2777687f else 0) else (if j < 514 then (if j = 513 then 0x800019526755a1cae51cb1a7f6fa4e838a8 else 0) else (if j = 514 then 0x800019f2555d9dd841caae26a73220884d8 else 0)))))) else (if j < 589 then (if j < 584 then (if j < 517 then (if j < 516 then (if j = 515 then 0x80001a22605064b8a563b36796fa3a868af else 0) else (if j = 516 then 0x800019067e48e72bb8c0b4e916e26880083 else 0)) else (if j < 518 then (if j = 517 then 0x800019be5b54675a88d0b66826c25781c9c else 0) else (if j < 519 then (if j = 518 then 0x8000194a7258279b00a5b4a956da567cca0 else 0) else (if j = 519 then 0x80001a8e555560a6e5f0b065d72e158c4d8 else 0)))) else (if j < 586 then (if j < 585 then (if j = 584 then 0x800a56ea5b76196ffc7da166a746577810f else 0) else (if j = 585 then 0x8000175a7a62ddaf5477aee8b6ee757c8a0 else 0)) else (if j < 587 then (if j = 586 then 0x8002779a8e61dfbffc0db12906da7c7949b else 0) else (if j < 588 then (if j = 587 then 0x800f66da4a7e541ffcc69be5777e4c7613c else 0) else (if j = 588 then 0x8006b75e87635c7ffc51ab68870e76760c0 else 0))))) else (if j < 595 then (if j < 591 then (if j < 590 then (if j = 589 then 0x800018a24a699c0c4516ad2777064c810cd else 0) else (if j = 590 then 0x800018c25163e27ce490b1a7c6c2677fcaf else 0)) else (if j < 593 then (if j = 591 then 0x800018927e5aa4be1026b62976b2797a889 else 0) else (if j < 594 then (if j = 593 then 0x8003e7c25e6e1b1ffc4aa8e7e6c674778e3 else 0) else (if j = 594 then 0x8000185a6557632c6cdcae67d6e668818a9 else 0)))) else (if j < 598 then (if j < 596 then (if j = 595 then 0x8000194e3362204ad937af66a6ee4d84cc5 else 0) else (if j < 597 then (if j = 596 then 0x8000196e4e61a319e527afe786f63d824cc else 0) else (if j = 597 then 0x800018fa5159e59a4521ae2797024c81cc3 else 0))) else (if j < 617 then (if j = 598 then 0x800019e23f54614869c9ada5f73e2c8a0cf else 0) else (if j < 658 then (if j = 617 then 0x80001846058de727017c9b65daa9ff58931 else 0) else (if j = 658 then 0x800017018a4823dd91f2976445d72473cf9 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 120 oHint uHint (120+k)) 656 7 := by
  decide +kernel


theorem checked : Rows 120 121 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row120

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
