import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row376

private def oHint (j : Nat) : Nat := (if j < 569 then (if j < 549 then (if j < 536 then (if j < 533 then (if j < 532 then (if j = 531 then 0x797b34a4a1e1bff4b17b3e18eeb78483425 else 0) else (if j = 532 then 0x783b358049e83f23c1c9371c0e7f9685001 else 0)) else (if j < 534 then (if j = 533 then 0x753b94fc3ee83ff491b440996edb907e810 else 0) else (if j < 535 then (if j = 534 then 0x733a159c56df3e64a5ac3c9d6e43678a401 else 0) else (if j = 535 then 0x6d7856803cd9bde495b33c9f6e37388e001 else 0)))) else (if j < 545 then (if j < 543 then (if j = 536 then 0x78fdc408def53c04955e2c98bfffa578c26 else 0) else (if j < 544 then (if j = 543 then 0x7479c65413e77b0401fc375f5ddb8c84401 else 0) else (if j = 544 then 0x76fd853414f7ff53d5c92e9b1f2bd177401 else 0))) else (if j < 546 then (if j = 545 then 0x7437072401e07903ce233f9fbd476484c25 else 0) else (if j < 547 then (if j = 546 then 0x713b060830eafdb431b32e5edeaf8982801 else 0) else (if j = 547 then 0x6ef7374819d8baf415f43d615d8b3e8e801 else 0))))) else (if j < 563 then (if j < 551 then (if j < 550 then (if j = 549 then 0x6ff6a73801db7af42601421efdc33e8582c else 0) else (if j = 550 then 0x6d76971401d7faa4cdf2465f5daf318841e else 0)) else (if j < 552 then (if j = 551 then 0x67b587d801d338e4f9e940e30d6f0e9040c else 0) else (if j < 562 then (if j = 552 then 0x6bf4183401d0f544b2234563cc97188e421 else 0) else (if j = 562 then 0xb1929ffe4b3f464ab5a1a80ed491f0dc9d4 else 0)))) else (if j < 566 then (if j < 564 then (if j = 563 then 0xb0126ffe003c48fae1c4ab8f3449d4e2dd8 else 0) else (if j < 565 then (if j = 564 then 0xb3530ffe23330b4aadada48d74e1ece21d5 else 0) else (if j = 565 then 0xaed2bffe2342ca8a159fa4cf04a5dedf1e5 else 0))) else (if j < 567 then (if j = 566 then 0xafd3dffdf53e4b1a35cf9dd014a5dfe35df else 0) else (if j < 568 then (if j = 567 then 0xad13effe544e8589f1969d90c4d1fcd65de else 0) else (if j = 568 then 0xad13effe174c8a2989ac9b10f4ade5dc9ed else 0)))))) else (if j < 690 then (if j < 574 then (if j < 571 then (if j < 570 then (if j = 569 then 0xadd40ffe1d4a067a35c1a091347de7dbde1 else 0) else (if j = 570 then 0xb5525ffe23398bea7996af4c5465d6e1df3 else 0)) else (if j < 572 then (if j = 571 then 0xaed2dffe034948ca25bfa8109415ccdf9f2 else 0) else (if j < 573 then (if j = 572 then 0xb6d3affe313f475ad5a3accd4451eddf1e6 else 0) else (if j = 573 then 0xafd2bffe474ec7b9e187a9cf6449dfd95f6 else 0)))) else (if j < 635 then (if j < 633 then (if j = 574 then 0xb3d39ffe47458a19c18ca18df4bdf1dd5ef else 0) else (if j < 634 then (if j = 633 then 0x29d37731bd9446d707e9ffd84b3c8f30a6b else 0) else (if j = 634 then 0x291207cdee85c6767ff3ffd87b18873765d else 0))) else (if j < 688 then (if j = 635 then 0x3690d766047cca66bfceffd7ba44903b287 else 0) else (if j < 689 then (if j = 688 then 0x455088361d70cae70b97ffd5d994c144a79 else 0) else (if j = 689 then 0x38526805df8a468757acffd6ea6cc03965f else 0))))) else (if j < 697 then (if j < 692 then (if j < 691 then (if j = 690 then 0x3c5156ddcb980657c7b9ffd53a8cbd35a84 else 0) else (if j = 691 then 0x2e500721dd96c436f7f0ffd67b509331a7b else 0)) else (if j < 693 then (if j = 692 then 0x411097bdbba1c2b80395ffd4aa6ce132a7b else 0) else (if j < 696 then (if j = 693 then 0x4610b81de78448d78f85ffd5b9a4d63d27e else 0) else (if j = 696 then 0x40cec729e38f47a743bfffd4ca4cb239698 else 0)))) else (if j < 702 then (if j < 698 then (if j = 697 then 0x37d01825c79445b723afffd6fa78b531e83 else 0) else (if j < 699 then (if j = 698 then 0x480f389213720aa72b83ffd64950ca3fe8c else 0) else (if j = 699 then 0x48ce57e99c94498757a0ffd4a9b8c4382b0 else 0))) else (if j < 703 then (if j = 702 then 0x504d7801959cc6e77ba1ffd269bcdd3a6b1 else 0) else (if j < 705 then (if j = 703 then 0x588ea83944a5c8581f81ffd1594cfc3b2bb else 0) else (if j = 705 then 0x574df9fd0da20827578bffd22930fd39ab9 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 520 then (if j < 461 then (if j < 458 then (if j < 421 then (if j = 420 then 0x803ff879547d3310b33a4cac75d343970ee else 0) else (if j < 440 then (if j = 421 then 0x803ff7a59071e3b3bb98526db5e32b970db else 0) else (if j = 440 then 0x803ff5b0cb94ee382e8d646cd6aaf77f8fb else 0))) else (if j < 459 then (if j = 458 then 0x803ff900f67835463210507369d95792569 else 0) else (if j < 460 then (if j = 459 then 0x803ff769618caf15ba395831aa216a8dd58 else 0) else (if j = 460 then 0x803ff64d44872dc646a457f2aa396e85961 else 0)))) else (if j < 464 then (if j < 462 then (if j = 461 then 0x803ff8190b8d2f65ba5b58b3d9c9628a55d else 0) else (if j < 463 then (if j = 462 then 0x803ff7313080729636524ab20a996f92d4f else 0) else (if j = 463 then 0x803ff7053a976c46026a4f727a89818e13c else 0))) else (if j < 508 then (if j < 465 then (if j = 464 then 0x803ff7452475b346327954b2ba1d598ad70 else 0) else (if j = 465 then 0x803ff6e8f582f0f6869a4c736a7d718b555 else 0)) else (if j < 509 then (if j = 508 then 0x803ff7d11383ee06e6574d737a29788c958 else 0) else (if j = 509 then 0x803ff7bccd6eb2b7668a4b344a216889d70 else 0))))) else (if j < 530 then (if j < 523 then (if j < 521 then (if j = 520 then 0x800014d6896a678bb935735c966a9baa188 else 0) else (if j < 522 then (if j = 521 then 0x8000152e376b2abba93c715c464aa2af57e else 0) else (if j = 522 then 0x800016a62c6c289b192d71dc367e9aabd87 else 0))) else (if j < 528 then (if j < 527 then (if j = 523 then 0x800015ea2c62e95b296e6fdd166a9cab585 else 0) else (if j = 527 then 0x800016c1d26b2a8af56a6fdc865e9aaf981 else 0)) else (if j < 529 then (if j = 528 then 0x8000174ddf61e92a75966e5d467e94abd89 else 0) else (if j = 529 then 0x800016e9de6c2a8ab1616e1cf67ea4ab180 else 0)))) else (if j < 710 then (if j < 601 then (if j = 530 then 0x80001649d06d2a4a81a16e9d567e98aa586 else 0) else (if j < 640 then (if j = 601 then 0x80001811a167a97a31966e1d268a95ac186 else 0) else (if j = 640 then 0x8000166d9e9319a99280422cfa0a1693d3e else 0))) else (if j < 750 then (if j < 719 then (if j = 710 then 0x800014b5de9d5c16b31136af9a9e0e9352d else 0) else (if j = 719 then 0x80051ffc718827138a23d017f83e03571d6 else 0)) else (if j < 765 then (if j = 750 then 0x800cdffd034a675516195c69290a467b988 else 0) else (if j = 765 then 0x80001873b23467966d4d3cb0d9765d80d38 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 376 oHint uHint (376+k)) 400 7 := by
  decide +kernel


theorem checked : Rows 376 377 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row376

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
