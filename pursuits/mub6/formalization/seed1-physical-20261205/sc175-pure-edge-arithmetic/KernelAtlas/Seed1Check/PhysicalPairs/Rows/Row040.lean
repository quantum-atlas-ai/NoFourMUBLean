import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row040

private def oHint (j : Nat) : Nat := (if j < 620 then (if j < 508 then (if j < 459 then (if j < 86 then (if j < 84 then (if j = 83 then 0xaa320247dd007d1771c90feffb30eff7917 else 0) else (if j < 85 then (if j = 84 then 0xa2f342b788007d5821d30baf2b0cf9f8133 else 0) else (if j = 85 then 0xa374d24bbf047ef741c201714ac8feffd27 else 0))) else (if j < 440 then (if j = 86 then 0xadee93e7830bb8287d9a202bdbccafffd10 else 0) else (if j < 458 then (if j = 440 then 0xcb9da1f331c094f3a3203f7ffadcc526ee9 else 0) else (if j = 458 then 0xb5604ab1861be6ec41f0a4e5c8e401bb5eb else 0)))) else (if j < 462 then (if j < 460 then (if j = 459 then 0xb71efa9d9420e5ec5ddca764d90c01c09d0 else 0) else (if j < 461 then (if j = 460 then 0xb5205a299d1be73b961e9f25492801c1dde else 0) else (if j = 461 then 0xb5615ad18425267b89f9a02628e001be1ed else 0))) else (if j < 464 then (if j < 463 then (if j = 462 then 0xb61fb9fd9118278c8e03a864494001bedcf else 0) else (if j = 463 then 0xb7601a658623e69c35eaa7a4693401c19c8 else 0)) else (if j < 465 then (if j = 464 then 0xb4e00a299616e78bf21da225591401bede3 else 0) else (if j = 465 then 0xb52119f9851a686bde25a2e4d93401c01dc else 0))))) else (if j < 578 then (if j < 575 then (if j < 509 then (if j = 508 then 0xb61f8a998f1c270c25f1a4a5091401bf9da else 0) else (if j < 510 then (if j = 509 then 0xb4a02a45881228bbf225a165491c01be9e6 else 0) else (if j = 510 then 0xb81fb9fd8f3223eba212a6e5c8c001be9dd else 0))) else (if j < 576 then (if j = 575 then 0x235387a863f657d6fe9c28468aa983ffede else 0) else (if j < 577 then (if j = 576 then 0x281286dca3f59c27962734458aa99bffea2 else 0) else (if j = 577 then 0x3752e7d07be55ae7fa50358a3a6d73ffe8a else 0)))) else (if j < 581 then (if j < 579 then (if j = 578 then 0x3492080082ec5846e6912e485b056bffea8 else 0) else (if j < 580 then (if j = 579 then 0x39119744c0ed5c4782173b073af578ffe7b else 0) else (if j = 580 then 0x45d218209ae01ab7d2423b8b6ac154ffe67 else 0))) else (if j < 583 then (if j < 582 then (if j = 581 then 0x3611574ca5e75e07ba1c35c86ad58cffe71 else 0) else (if j = 582 then 0x3d51784068df9817a2a22d8b6ae967ffe85 else 0)) else (if j < 619 then (if j = 583 then 0x4250b7a0bbe31bc7ba2a39498b1d6dffe5d else 0) else (if j = 619 then 0xb23420069f9c23e56b3034bf98dd2c352f9 else 0)))))) else (if j < 646 then (if j < 626 then (if j < 623 then (if j < 621 then (if j = 620 then 0xb47290066ea56605af0739bcf96150356ca else 0) else (if j < 622 then (if j = 621 then 0xb374f0ba77a66514eb0d32bff8a94935ee7 else 0) else (if j = 622 then 0xb0743006799925b5b3373afe88756e28efc else 0))) else (if j < 624 then (if j = 623 then 0xaab4f006bf922165c74f3d3dd82d3b3231e else 0) else (if j < 625 then (if j = 624 then 0xb07220065399265667243a7c59457c2b2d7 else 0) else (if j = 625 then 0xaa32500667942496cb2a42b9f8c5822baf5 else 0)))) else (if j < 629 then (if j < 627 then (if j = 626 then 0xb2b6b0065ea7e4158f3132bf98b5632b2fd else 0) else (if j < 628 then (if j = 627 then 0xb5f5300631a66775a32b30bfe9198d236de else 0) else (if j = 628 then 0xa87800429d92e105b36835fff7b95d25348 else 0))) else (if j < 631 then (if j < 630 then (if j = 629 then 0xadf310063a97e67693363c3c38dda521ae9 else 0) else (if j = 630 then 0xaf36d2430085df324bb6323ff8c1332d31d else 0)) else (if j < 632 then (if j = 631 then 0xa8b653b2fd6da093935c357ff8014a2ff1f else 0) else (if j = 632 then 0xb173c006b393e085178f3d7c39518522ee1 else 0))))) else (if j < 652 then (if j < 649 then (if j < 647 then (if j = 646 then 0x2d10a7c43dec5b4756962b08cac173ffeb7 else 0) else (if j < 648 then (if j = 647 then 0x3951b710aae6dee889e640090a697fffe65 else 0) else (if j = 648 then 0x45d11754c2e1de986de1434a2ab962ffe4f else 0))) else (if j < 650 then (if j = 649 then 0x44d016cce1e0a1c8e99545093ad97bffe33 else 0) else (if j < 651 then (if j = 650 then 0x3dd017e861e11c37f262340b1ac564ffe79 else 0) else (if j = 651 then 0x3a0f180064e8d7e706ba2b493b695cffe9d else 0)))) else (if j < 655 then (if j < 653 then (if j = 652 then 0x4410586070e598873691354aab313dffe89 else 0) else (if j < 654 then (if j = 653 then 0x4c10282892dc57e83a69380c7b1d4cffe56 else 0) else (if j = 654 then 0x3c8e474ca5e89d776e3534880b6975ffe6f else 0))) else (if j < 657 then (if j < 656 then (if j = 655 then 0x4d0f5710e7dd1f48f1b2424a4b2d68ffe2a else 0) else (if j = 656 then 0x504ea79cbfe117488a423c0b0b8d46ffe46 else 0)) else (if j < 658 then (if j = 657 then 0x4e0e4798a4dcd8b90638370c1b6d59ffe3d else 0) else (if j = 658 then 0x574fc5ecd2dc153d1da8480ccb1d34ffe22 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 450 then (if j < 253 then (if j < 124 then (if j < 114 then (if j < 76 then (if j < 61 then (if j = 59 then 0x803ff821e77e1e61f3bc276a69ee6d436c2 else 0) else (if j = 61 then 0x803ff939878a1f00c7e521eb69a25248ae1 else 0)) else (if j < 78 then (if j = 76 then 0x800016ca857317985e6f47e589bcd6bf246 else 0) else (if j < 113 then (if j = 78 then 0x80001422ed785159fe9748e6c958dab865e else 0) else (if j = 113 then 0x800016cd88879ef80aaf726199994ba0de3 else 0)))) else (if j < 117 then (if j < 115 then (if j = 114 then 0x80001725b793a5e69e297621fa1d6c971b6 else 0) else (if j = 115 then 0x800018a19ea7dfa6420f7a6289ed81885cd else 0)) else (if j < 118 then (if j = 117 then 0x80001751b09a9bc7627974a289a566931e5 else 0) else (if j < 122 then (if j = 118 then 0x800017b1b38c5d673e8677a269755f985da else 0) else (if j = 122 then 0x800017a56f786228668575a159b53ea35d7 else 0))))) else (if j < 187 then (if j < 127 then (if j < 126 then (if j = 124 then 0x80001749c18f60f7b630752289f55a969d0 else 0) else (if j = 126 then 0x800018659b8965b6fa0b7b61da0560961ba else 0)) else (if j < 166 then (if j = 127 then 0x80001775e88aa276e62c7862c9c169961bd else 0) else (if j < 172 then (if j = 166 then 0x80001bf94156e216ae9487d9a78df983a5d else 0) else (if j = 172 then 0x80388ffe3815a9f322054e601a99aeb759c else 0)))) else (if j < 242 then (if j < 188 then (if j = 187 then 0x803ffdbde448653669a12fa05ac18ae616e else 0) else (if j < 200 then (if j = 188 then 0x803ffc79d64d684779773c9e4a5dbcd6982 else 0) else (if j = 200 then 0x800018d56071ac2766068999365e439860c else 0))) else (if j < 245 then (if j = 242 then 0x80001dc0c56ee075b297835a5781e18d656 else 0) else (if j < 246 then (if j = 245 then 0x80001e28e4571fe5fab38899c79dd88a658 else 0) else (if j = 246 then 0x80001b49994d2456428588d8e7d20680657 else 0)))))) else (if j < 359 then (if j < 261 then (if j < 255 then (if j < 254 then (if j = 253 then 0x80080ffc465b5fc632bd805c3795c79024b else 0) else (if j = 254 then 0x80001e088f6062867ea083da6775ea8925e else 0)) else (if j < 256 then (if j = 255 then 0x80001dd0b15b63b6ae8187da578de88824f else 0) else (if j < 258 then (if j = 256 then 0x80034ffc6a589eb5bed3851ad791c48fa54 else 0) else (if j = 258 then 0x8000cffc5c47a3560ac68499e7addd88e63 else 0)))) else (if j < 292 then (if j < 263 then (if j = 261 then 0x80001dbd20492365de98895947dde386e53 else 0) else (if j = 263 then 0x8007dffc92466245aebe859b17e9cb8ae47 else 0)) else (if j < 326 then (if j = 292 then 0x80001975c269dc6992107620669574a1e82 else 0) else (if j < 357 then (if j = 326 then 0x800015fe5c77d3ba6a724ba0087d39db211 else 0) else (if j = 357 then 0x8000184aa89cdfca3c4278a39accdd7e250 else 0))))) else (if j < 397 then (if j < 373 then (if j < 372 then (if j = 359 then 0x80001722ab93a32bb41874a31aa0da86655 else 0) else (if j = 372 then 0x800018968c982408f06a7c222ab8d885648 else 0)) else (if j < 374 then (if j = 373 then 0x800019465c9eded7152480e1daccf67b644 else 0) else (if j < 375 then (if j = 374 then 0x80001772b58f62ea546977a33a94e183650 else 0) else (if j = 375 then 0x8000194a8498e03734f181625aa4ec7e641 else 0)))) else (if j < 441 then (if j < 418 then (if j = 397 then 0x800015915992228a224a4397aa163d99a4e else 0) else (if j < 421 then (if j = 418 then 0x800393b6a86e490ffe2949de47ed49ec205 else 0) else (if j = 421 then 0x8000157a61760b3d4a67531ed7716fdda0b else 0))) else (if j < 442 then (if j = 441 then 0x8000185a79975f99e09f7a62ea9cee7fa4e else 0) else (if j < 449 then (if j = 442 then 0x800018c670a057b7f5647d632abd0276a4a else 0) else (if j = 449 then 0x80001a8641a0197336388d1fcac51874e35 else 0))))))) else (if j < 638 then (if j < 565 then (if j < 455 then (if j < 452 then (if j < 451 then (if j = 450 then 0x8000194a6597daf7556381a26a8d0479643 else 0) else (if j = 451 then 0x800019a63d9f592565f08620eabd157623f else 0)) else (if j < 453 then (if j = 452 then 0x800019c24a97a0a64d4685a11a98fb7da3d else 0) else (if j < 454 then (if j = 453 then 0x800019aa53996014d5a585a07aa5097c63b else 0) else (if j = 454 then 0x800019f66d9d17946e0c87e18a991574e3b else 0)))) else (if j < 516 then (if j < 512 then (if j = 455 then 0x80001a2a4c9f5283f2888ca02a952f70e39 else 0) else (if j = 512 then 0x80001382c860761ca44b632565e6bd56680 else 0)) else (if j < 562 then (if j = 516 then 0x800015928152f698495469a5760eb751e7a else 0) else (if j < 564 then (if j = 562 then 0x803ff8f35e6f8b868a4b88d2c7229860ecc else 0) else (if j = 564 then 0x803ff7e75f5111570a8a929276fe75622d4 else 0))))) else (if j < 572 then (if j < 567 then (if j < 566 then (if j = 565 then 0x803ff92b6262ce564e4d925326f67558af1 else 0) else (if j = 566 then 0x803ff81b67500ce77aa4995306b27256af5 else 0)) else (if j < 568 then (if j = 567 then 0x803ffa03c671c47696028d52272e9e5a2d4 else 0) else (if j < 569 then (if j = 568 then 0x803ff98fa9648906423c961276e67754efd else 0) else (if j = 569 then 0x803ff98b756c4566ea63919366ba9a53aed else 0)))) else (if j < 588 then (if j < 573 then (if j = 572 then 0x803ff83b2577cd85fa968b13c6a2975d2e6 else 0) else (if j < 574 then (if j = 573 then 0x803ff9ab5d828bf512298a13b6e68c576f9 else 0) else (if j = 574 then 0x803ff897a56d4d659a419451c6ce925aae2 else 0))) else (if j < 636 then (if j = 588 then 0x80024316d967b08ee0016424762ea75ae7c else 0) else (if j < 637 then (if j = 636 then 0x8000183a6b9ca6f5096b5fa48a321492d50 else 0) else (if j = 637 then 0x800018da51a8a38519645fa42a7a119154c else 0)))))) else (if j < 707 then (if j < 643 then (if j < 640 then (if j < 639 then (if j = 638 then 0x80001852af902915c104586579e60e98964 else 0) else (if j = 639 then 0x800017aa828b29f6094b5d64c9e20c9556b else 0)) else (if j < 641 then (if j = 640 then 0x800018b26398e416613e5d249a260394168 else 0) else (if j < 642 then (if j = 641 then 0x800017da2b9ca595f19e61e3ea4e098f960 else 0) else (if j = 642 then 0x8000188623a1631549bc6563ea460d8ed51 else 0)))) else (if j < 645 then (if j < 644 then (if j = 643 then 0x8000189e04a7a185c1b864239a86068d158 else 0) else (if j = 644 then 0x8000191e00ad9f2519d567e38a7e078d549 else 0)) else (if j < 703 then (if j = 645 then 0x800018e27298a5053d5d61e4b9f21792554 else 0) else (if j < 706 then (if j = 703 then 0x803ff319c4afd74773663da3091064a7b8e else 0) else (if j = 706 then 0x803fcbe81b945a13e7ff3161397037b1fbe else 0))))) else (if j < 747 then (if j < 709 then (if j < 708 then (if j = 707 then 0x800017ee55a76544b59960a45a7a1091545 else 0) else (if j = 708 then 0x800018ba15b0de1555ce65a3aa9e058d14b else 0)) else (if j < 745 then (if j = 709 then 0x8000179e0ea7a2f569e96463ba86068dd52 else 0) else (if j < 746 then (if j = 745 then 0x803ff8e424c116d53fe0382099005faf7aa else 0) else (if j = 746 then 0x80388a0c01bf19951b9b49df5890c1aa348 else 0)))) else (if j < 766 then (if j < 748 then (if j = 747 then 0x80338c7c019b1ba54367521f88a4fd9d316 else 0) else (if j < 749 then (if j = 748 then 0x8031ac4801a11ba50b68539f78950c9fafe else 0) else (if j = 749 then 0x8032bca40199dc64f766559eb86d09a0f0a else 0))) else (if j < 778 then (if j = 766 then 0x803ff6fd9574a2931bf12beb6a16553cec5 else 0) else (if j < 779 then (if j = 778 then 0x803e476d8e74e39247ff30ea79c23a47ec3 else 0) else (if j = 779 then 0x803ff5d5f8932582ff36306b398e8934ec8 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 40 oHint uHint (40+k)) 736 7 := by
  decide +kernel


theorem checked : Rows 40 41 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row040

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
