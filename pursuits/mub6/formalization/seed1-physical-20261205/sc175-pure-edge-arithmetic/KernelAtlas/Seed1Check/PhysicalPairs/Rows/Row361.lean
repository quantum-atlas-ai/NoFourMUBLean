import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row361

private def oHint (j : Nat) : Nat := (if j < 572 then (if j < 550 then (if j < 543 then (if j < 534 then (if j < 532 then (if j = 531 then 0x74bff3a8b5fe3f2395892917eed7fd74443 else 0) else (if j < 533 then (if j = 532 then 0x743e34a86afffd22c9de25db9e47f476437 else 0) else (if j = 533 then 0x70bf44185afffd93a9d23098ceaff56dc42 else 0))) else (if j < 535 then (if j = 534 then 0x6e3fb48c5efffdc371bd221d3e9be97ac11 else 0) else (if j < 536 then (if j = 535 then 0x673e65a02cfcbef31dbb1e5f7ee7b082401 else 0) else (if j = 536 then 0x747d83ad0ffff7841d7f20191eeff669086 else 0)))) else (if j < 546 then (if j < 544 then (if j = 543 then 0x713d256c2ffff8e30e17241f4db3f373c33 else 0) else (if j < 545 then (if j = 544 then 0x73fcb4b06bff399385e6289b2e07ff68474 else 0) else (if j = 545 then 0x70bab65401fb78829a402c5f8d53c776846 else 0))) else (if j < 548 then (if j < 547 then (if j = 546 then 0x6cfd55585ffffa835dc31c1eee63e073c42 else 0) else (if j = 547 then 0x697cc66c07fb7bc29a041fe1be13b782c01 else 0)) else (if j < 549 then (if j = 548 then 0x69b5184401df33e36e4d3ae38c673f84c58 else 0) else (if j = 549 then 0x6b7a568c01f57a72fa172e9ecdeb967904a else 0))))) else (if j < 565 then (if j < 553 then (if j < 551 then (if j = 550 then 0x68faf65001f2f9a3b60c309f6deb947a837 else 0) else (if j < 552 then (if j = 551 then 0x627a172401f0b803cdf72423fddf738441b else 0) else (if j = 552 then 0x6837f78001ebb4439e382ca4bccb7982434 else 0))) else (if j < 563 then (if j < 562 then (if j = 553 then 0x64b298ec01d470049a433fa50c2b0886471 else 0) else (if j = 562 then 0xbc954ffe3446c8fb055ebf8a54f9d4d21ee else 0)) else (if j < 564 then (if j = 563 then 0xb9d4effdee430b6b098cc00bf4adafd89f2 else 0) else (if j = 564 then 0xbcd58ffe0f3b8d5ae172bb09c535ccd71ef else 0)))) else (if j < 568 then (if j < 566 then (if j = 565 then 0xb8d53ffe0f4a0d0a4d62ba0b5501bed4a00 else 0) else (if j < 567 then (if j = 566 then 0xb8967ffde5458d5a5d95b20cb505bfd8df8 else 0) else (if j = 567 then 0xb8968ffe4055885a4d4db38bc53deccc5f6 else 0))) else (if j < 570 then (if j < 569 then (if j = 568 then 0xb716affe0753ccd9c168b00cd519cad2607 else 0) else (if j = 569 then 0xb856bffe0d50892a757db50ce4edcfd1df9 else 0)) else (if j < 571 then (if j = 570 then 0xbf151ffe13424e2aa955c6c8a4cdaed620e else 0) else (if j = 571 then 0xb8d5bffdf54f8b8a557ebc4cf48daad520c else 0)))))) else (if j < 695 then (if j < 688 then (if j < 633 then (if j < 573 then (if j = 572 then 0xc196bffe2347c9ab1d5bc64884c5cbd41ff else 0) else (if j < 574 then (if j = 573 then 0xbb559ffe35558a9a313cc0caa4c1c3cee10 else 0) else (if j = 574 then 0xbe967ffe354e0c7a1542b8c91529dfd2607 else 0))) else (if j < 634 then (if j = 633 then 0x2b92a685ab9e4b26cfcaf5dd9b5c014227b else 0) else (if j < 635 then (if j = 634 then 0x2cd116f9ef8b4b365bd0f41dbb20014aa6f else 0) else (if j = 635 then 0x37d006a1f8870e167fb9f79d1a74014ae95 else 0)))) else (if j < 691 then (if j < 689 then (if j = 688 then 0x43cf479a0a7acd36cb96ffda59dc2551289 else 0) else (if j < 690 then (if j = 689 then 0x3590d75dcb9508f717aaffdb6ab01f45e75 else 0) else (if j = 690 then 0x3a504671a0a5493773b2ffd9aae01a41e98 else 0))) else (if j < 693 then (if j < 692 then (if j = 691 then 0x308f065dcf9f08a6c3d6f85b4b640143690 else 0) else (if j = 692 then 0x408f67419cadc5a7bf88ffd8aa984e3ee91 else 0)) else (if j < 694 then (if j = 693 then 0x454fa781d38fcb474b7cffda29dc4049290 else 0) else (if j = 694 then 0x4f8ed79dd9850e37137bffd899843e50ea1 else 0))))) else (if j < 702 then (if j < 698 then (if j < 696 then (if j = 695 then 0x560fa7a19b9b4b27d35fffd6997c6e4da9d else 0) else (if j < 697 then (if j = 696 then 0x3f8d7695c09c4a86efbbffd94a9c0c462ad else 0) else (if j = 697 then 0x34cdd731c59e47f6dbb4ffdbaab8133ce9f else 0))) else (if j < 700 then (if j < 699 then (if j = 698 then 0x474dc7b6187a8d06e77effdaf980304baa0 else 0) else (if j = 699 then 0x48cd473187a18c570396ffd959f02744ac3 else 0)) else (if j < 701 then (if j = 700 then 0x574ef8b9978e4cc75b57ffd7b91c724e29e else 0) else (if j = 701 then 0x594e18ed7a84d0f6ab77ffd7c90046526c1 else 0)))) else (if j < 705 then (if j < 703 then (if j = 702 then 0x518cf79570a94a271f92ffd689f04747ec1 else 0) else (if j < 704 then (if j = 703 then 0x5a4ec8111ab10ba7bb6dffd5897071482c4 else 0) else (if j = 704 then 0x628f2931389b4d47575effd4f8ec8851ab2 else 0))) else (if j < 745 then (if j < 706 then (if j = 705 then 0x59cda964fbadcb370f76ffd649447346ec7 else 0) else (if j = 706 then 0x69cf3be89b9350a66773ffd448609254aca else 0)) else (if j < 747 then (if j = 745 then 0x698efa9471b18de71378ffd318bc964e2db else 0) else (if j = 747 then 0x77532d4001a11476873ee753d7fcf15d2c8 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 465 then (if j < 460 then (if j < 458 then (if j < 440 then (if j = 420 then 0x803e58a53683f0b00782506e156f3a91900 else 0) else (if j = 440 then 0x803ff50096a56ce892a75eabd702fc86ce9 else 0)) else (if j < 459 then (if j = 458 then 0x803ff8b8fb7978f615e662b18a5caea1588 else 0) else (if j = 459 then 0x803ff7056b8f72959a0f69efea9cbf9d979 else 0))) else (if j < 462 then (if j < 461 then (if j = 460 then 0x803ff5cd4c89714636816930daacc895d80 else 0) else (if j = 461 then 0x803ff7bd128fb2d5a23369b21a48bb9a17d else 0)) else (if j < 463 then (if j = 462 then 0x803ff6d53781b636122e5e700b08c4a1d73 else 0) else (if j < 464 then (if j = 463 then 0x803ff69d439a2fa5d24860b08af8de9d95f else 0) else (if j = 464 then 0x803ff6dd2a76f6c62a5466f0da94b29a98f else 0))))) else (if j < 682 then (if j < 509 then (if j < 508 then (if j = 465 then 0x803ff67cf883f4866e7c5e716ae4cf9a977 else 0) else (if j = 508 then 0x803ff7711985b1a6ce315fb19aa4cf9c578 else 0)) else (if j < 510 then (if j = 509 then 0x803ff754cd6eb677626a5d725a98c59918d else 0) else (if j < 640 then (if j = 510 then 0x803ff6d4ce89aff7468c56f2aa55069298f else 0) else (if j = 640 then 0x800016e1848f5a09f26f54abf9a98f9cd7f else 0)))) else (if j < 687 then (if j < 685 then (if j = 682 then 0x80001b5ce1a526f57de6d9582859ac5e1de else 0) else (if j = 685 then 0x80001e0053a0e7349216e55778419959de4 else 0)) else (if j < 710 then (if j = 687 then 0x80001c68a5a6e6250a03de1838619f5cdda else 0) else (if j < 719 then (if j = 710 then 0x80001525b29f5ac6d3273a2eca11d99a568 else 0) else (if j = 719 then 0x80096ffc96826593c61ed71a1831a9605d0 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 361 oHint uHint (361+k)) 416 6 := by
  decide +kernel


theorem checked : Rows 361 362 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row361

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
