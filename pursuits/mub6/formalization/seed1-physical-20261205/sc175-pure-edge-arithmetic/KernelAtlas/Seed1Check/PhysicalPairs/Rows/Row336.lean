import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row336

private def oHint (j : Nat) : Nat := (if j < 583 then (if j < 469 then (if j < 388 then (if j < 386 then (if j < 385 then (if j = 384 then 0x3eb513f41aa65ceffe916089af7d5c91670 else 0) else (if j = 385 then 0x3db4147030a7dadffe775bc8ef81888f669 else 0)) else (if j < 387 then (if j = 386 then 0x3a72b3ac709e9b2ffe8a68481f19788fa6c else 0) else (if j = 387 then 0x3ab2246860a45a6ffe6063c85f5d889264e else 0))) else (if j < 466 then (if j < 421 then (if j = 388 then 0x38b4c40012a29dcffe9764c90f49678ae85 else 0) else (if j = 421 then 0x76aed932d8355af93a01a4e4651491553ff else 0)) else (if j < 467 then (if j = 466 then 0x373193e456a859cffe8664c82fad9188259 else 0) else (if j < 468 then (if j = 467 then 0x343383ec09a7dcaffea461c84fa9867f296 else 0) else (if j = 468 then 0x35b3045801ab5cdfda8862894fd97784e6d else 0))))) else (if j < 474 then (if j < 471 then (if j < 470 then (if j = 469 then 0x33f164783aa8da3ffe746147bfbda584268 else 0) else (if j = 470 then 0x333043a4809f199ffe936a06df3daa82674 else 0)) else (if j < 472 then (if j = 471 then 0x33aea3e49ba0991ffe6b6d46ff4dae88a43 else 0) else (if j < 473 then (if j = 472 then 0x30f3345814a45cdffe8863478f958384e8d else 0) else (if j = 473 then 0x3372433c40a31ceffea96d486f6d6783e81 else 0)))) else (if j < 476 then (if j < 475 then (if j = 474 then 0x2f3064304ea51b3ffe706a472fb9868825c else 0) else (if j = 475 then 0x2d6f63087ba01b6ffea071867f818481a75 else 0)) else (if j < 580 then (if j = 476 then 0x2bb083a42eaa1b6fd2a86886dffd907868e else 0) else (if j < 582 then (if j = 580 then 0x6cc7aca15a51c67ffdc4d7d3e7140dfa5b2 else 0) else (if j = 582 then 0x74ca3bf17e5c084ffd88d3d6866055e99bc else 0)))))) else (if j < 659 then (if j < 653 then (if j < 650 then (if j < 646 then (if j = 583 then 0x7208acbd6f5e031ffdaecfd3f6b81ef81e0 else 0) else (if j = 646 then 0x6f88bc452b5e8cff419fd655e69001eae03 else 0)) else (if j < 651 then (if j = 650 then 0x7989dc2d555ccbdf4993cb96e68001f7dec else 0) else (if j < 652 then (if j = 651 then 0x7d893be5795bca1ffd75cf5805f850f11b7 else 0) else (if j = 652 then 0x7907ebf167538a8ffd9ed2d7268443f6d8a else 0)))) else (if j < 655 then (if j < 654 then (if j = 653 then 0x800a9be9935b473ffd89c65766743bfbdb0 else 0) else (if j = 654 then 0x7c889c956862078f9d80c915f63401fedfe else 0)) else (if j < 656 then (if j = 655 then 0x7d4b1c698264c3af85a8bc9596c80effe01 else 0) else (if j < 657 then (if j = 656 then 0x868b6bcd9b5f865fed89bad7f67045ffdbd else 0) else (if j = 657 then 0x89cd3b8da567470ffd62b899261c48f91de else 0))))) else (if j < 664 then (if j < 661 then (if j < 660 then (if j = 659 then 0x803ae0e4c0a69c7ac7ff145a3fdd9ba2de9 else 0) else (if j = 660 then 0x7cfa3110d7a91b5a5bff1a985f756e9de4a else 0)) else (if j < 662 then (if j = 661 then 0x7cfaa0c0cda81d0a77ff1bda1f89649e22d else 0) else (if j < 663 then (if j = 662 then 0x7db901e8d3a11b5a1bff139b9f9db7961fe else 0) else (if j = 663 then 0x81bbf0d0c4a0ddbadbff0ddaafeda4a99d4 else 0)))) else (if j < 666 then (if j < 665 then (if j = 664 then 0x7db8d1e8d2a31aca1bff185a8f4d9296a32 else 0) else (if j = 665 then 0x7638019ceeaa5a19b3ff1b5a3fc1ad8da19 else 0)) else (if j < 668 then (if j = 666 then 0x79795140fca65af9dbff16d91fa1b898a0d else 0) else (if j < 669 then (if j = 668 then 0x75fa4040fcb05bfa23f71d57dffd8a98e1e else 0) else (if j = 669 then 0x79bb3084e6a69daa47ff171a7fe17f9da0c else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 540 then (if j < 369 then (if j < 360 then (if j < 342 then (if j < 340 then (if j < 339 then (if j = 338 then 0x8038370a5172a3ba255179d7f8d401b33a0 else 0) else (if j = 339 then 0x8039f8164967e1e9c5787796b91001b5ba6 else 0)) else (if j < 341 then (if j = 340 then 0x803a2836a0651f5a392b7a15c8e801b6bae else 0) else (if j = 341 then 0x803746aa0a6e25da91867c98692c01b1782 else 0))) else (if j < 344 then (if j < 343 then (if j = 342 then 0x803987aa4854a36b256d7c96994001af7a1 else 0) else (if j = 343 then 0x803986c283665f9ae9718116590c01aff9c else 0)) else (if j < 345 then (if j = 344 then 0x803aa7fa535ca26a9d617616e8e401adfd4 else 0) else (if j < 346 then (if j = 345 then 0x8039d6fabb65dfeb051e7d96b8b801af3bb else 0) else (if j = 346 then 0x803cd7da7150de6b25997cd5192401a97d6 else 0))))) else (if j < 364 then (if j < 362 then (if j < 361 then (if j = 360 then 0x8002963aad9bd36a5d7c5b64ca8801e7607 else 0) else (if j = 361 then 0x80016726739a522a1da657246a9401ec209 else 0)) else (if j < 363 then (if j = 362 then 0x800316366ca0d6fa317c5c23fa9801e8e07 else 0) else (if j = 363 then 0x8003950ea39f177aad6d5ee47a8001e81fe else 0))) else (if j < 366 then (if j < 365 then (if j = 364 then 0x8000c6a64fa1d5d985b956249aa801eae0c else 0) else (if j = 365 then 0x8000660e7c9d1589b1be56e58a8401e9e06 else 0)) else (if j < 367 then (if j = 366 then 0x8002d69e8097551abd6f5de3ba7801ebe01 else 0) else (if j < 368 then (if j = 367 then 0x8000b7664f93d799d5905b23ea6801e9219 else 0) else (if j = 368 then 0x8001c5aa789b55ba75ad59e4ba7c01ee1f7 else 0)))))) else (if j < 508 then (if j < 422 then (if j < 371 then (if j < 370 then (if j = 369 then 0x800016d642961629c1d556a4ba6412eb205 else 0) else (if j = 370 then 0x800016ae129fd89949e157246a741ce8a07 else 0)) else (if j < 376 then (if j = 371 then 0x8001d5ae38a61989d1ae59a45a9c01eb602 else 0) else (if j = 376 then 0x800096465e9a5a2a057a5e643a6801e7a0d else 0))) else (if j < 460 then (if j < 459 then (if j = 422 then 0x803af79de058661addb37917494001a9bbd else 0) else (if j = 459 then 0x8000167a76a0118a01d34c66f99063bcaa6 else 0)) else (if j < 461 then (if j = 460 then 0x800015d6589a12eab5ef4ba6b9684fc0ebb else 0) else (if j < 463 then (if j = 461 then 0x8000166a4c9c538a65d74de5e99068bceac else 0) else (if j = 463 then 0x8000169a7aa04f997a074d26b99488b629b else 0))))) else (if j < 524 then (if j < 520 then (if j < 509 then (if j = 508 then 0x8000169a5294d17ad1ea49a6696061bfabe else 0) else (if j = 509 then 0x800016360d82d69bb2034c6598fc56c1ade else 0)) else (if j < 523 then (if j = 520 then 0x803ff03231f568d8a53f6d5abe7b3d3e8c4 else 0) else (if j = 523 then 0x803ff22592ef2ba765986c9b7e67533d4b2 else 0))) else (if j < 537 then (if j < 536 then (if j = 524 then 0x803ff2d193f52aa6dd856bdb6e4f19454d6 else 0) else (if j = 536 then 0x800346068bc511c79ddc8c5aaa34018e362 else 0)) else (if j < 538 then (if j = 537 then 0x803a1b760a5b97e55ad8416699044bffe0e else 0) else (if j < 539 then (if j = 538 then 0x80397a45e4531ec576f74626392c46ffdfd else 0) else (if j = 539 then 0x80390a91b66b5e5512d2486648f029ffe1e else 0))))))) else (if j < 604 then (if j < 560 then (if j < 555 then (if j < 542 then (if j < 541 then (if j = 540 then 0x8038aaca0a665d14caa94824d8c84bffe1e else 0) else (if j = 541 then 0x803959ad865f60a6030849a6c93038ffdf3 else 0)) else (if j < 554 then (if j = 542 then 0x8038793dde64231522ca4a64e91c2cffe1e else 0) else (if j = 554 then 0x803a2a4635509b75e2cb3fe5e9444effe0c else 0))) else (if j < 557 then (if j < 556 then (if j = 555 then 0x80395a6642611ba5768c42e498f852ffe23 else 0) else (if j = 556 then 0x803998c1e95122c612f54565f9802bffe0a else 0)) else (if j < 558 then (if j = 557 then 0x8038a9ce04555e6612cb4964b8f473ffde7 else 0) else (if j < 559 then (if j = 558 then 0x8038394e0966a16572994a63f8f047ffe1d else 0) else (if j = 559 then 0x8038a83de759e38676d04ba4792c57ffdf2 else 0))))) else (if j < 569 then (if j < 563 then (if j < 561 then (if j = 560 then 0x803a38da3b4d5fe686bc4225096c4effe07 else 0) else (if j = 561 then 0x8039e9addb5bdd9662da43e679443fffe01 else 0)) else (if j < 568 then (if j = 563 then 0x8036b72d59ffe115a563611b4e34fd941f0 else 0) else (if j = 568 then 0x803725f5b7ffe2b5d92c601a1e490e8d20b else 0))) else (if j < 571 then (if j < 570 then (if j = 569 then 0x8037f6a97dffe095c5615f9a5e891f8d5e9 else 0) else (if j = 570 then 0x8035a6f988ffe2f48d69635aade0e696e11 else 0)) else (if j < 572 then (if j = 571 then 0x8036c69177ffe2e5955361dade0508911ff else 0) else (if j < 573 then (if j = 572 then 0x803747196bffe104b19562da4e510e911ed else 0) else (if j = 573 then 0x8037a7456affe344b5665f1a1e491193df3 else 0)))))) else (if j < 757 then (if j < 752 then (if j < 630 then (if j < 607 then (if j = 604 then 0x803ffbe02ee69c74ae4c5b1bceae7a5cd44 else 0) else (if j = 607 then 0x803ffa0c18e1e753ea69675d0df31d444ee else 0)) else (if j < 631 then (if j = 630 then 0x800016d9f25eb0352a9158a555def79797b else 0) else (if j = 631 then 0x800018ade23435d75df155a585eee59e975 else 0))) else (if j < 754 then (if j < 753 then (if j = 752 then 0x8000149e148924cda0f144dc69e178f9555 else 0) else (if j = 753 then 0x800014fa208a248e28ab411c69ed70fc55e else 0)) else (if j < 755 then (if j = 754 then 0x800023da4186a23e9ce842dca9f55cffd59 else 0) else (if j < 756 then (if j = 755 then 0x8000c48e3883231e2ce2431c99e967ffd4e else 0) else (if j = 756 then 0x800013fe497ca25e8903449cd9d55efed57 else 0))))) else (if j < 767 then (if j < 761 then (if j < 760 then (if j = 757 then 0x8000153a3791a1bcc4eb475df9ed7eeb562 else 0) else (if j = 760 then 0x800384763a7763cf1cce441c19b961ffd65 else 0)) else (if j < 762 then (if j = 761 then 0x8000151a4c87e1de609e40dd49ed5ffa96c else 0) else (if j < 766 then (if j = 762 then 0x8000341e547a608fb0cc425c69bd7cffd4b else 0) else (if j = 766 then 0x800017a93b7820c6e33a55983a595cdf1b6 else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x800017595981a3264b0a57585a416fd79c0 else 0) else (if j = 778 then 0x800017a92675a135ff8b53571a755ae21c2 else 0)) else (if j < 781 then (if j = 780 then 0x800017713586e2956b535516fa8568d9dcc else 0) else (if j < 782 then (if j = 781 then 0x8000187121855ec6532f59176a8d79d35bd else 0) else (if j = 782 then 0x800018552e926065c2ff5a973aa581cc5c9 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 336 oHint uHint (336+k)) 432 15 := by
  decide +kernel


theorem checked : Rows 336 337 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment pass336 (append_segment pass352 pass368)) (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)))))

end Row336

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
