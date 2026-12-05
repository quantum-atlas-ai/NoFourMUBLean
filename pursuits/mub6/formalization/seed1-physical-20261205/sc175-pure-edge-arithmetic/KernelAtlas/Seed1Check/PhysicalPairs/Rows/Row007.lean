import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row007

private def oHint (j : Nat) : Nat := (if j < 286 then (if j < 195 then (if j < 118 then (if j < 116 then (if j < 115 then (if j = 112 then 0xc4218b7964da0563db0aa65b6006f36134d else 0) else (if j = 115 then 0xc8e06bd96fe5c033e708a45c0006fb58766 else 0)) else (if j < 117 then (if j = 116 then 0xc5e15be17de10353b6e4a05c0006f560f58 else 0) else (if j = 117 then 0xc0e24b397bd54015031fa519f09afd60b3d else 0))) else (if j < 123 then (if j < 120 then (if j = 118 then 0xc422fb617fdc00849b0aa4da30070061757 else 0) else (if j = 120 then 0xc3a38c7987cf83c4f2a7a61b20070063b38 else 0)) else (if j < 125 then (if j = 123 then 0xc8210b0d86e600140f19a75c000eea54f78 else 0) else (if j = 125 then 0xc5a35ba1a3d98154becba59bb006ec5c362 else 0)))) else (if j < 267 then (if j < 203 then (if j < 202 then (if j = 195 then 0xb6d06006e66c66b523ad7b6d7a6e8301a2b else 0) else (if j = 202 then 0xa31070068d85e7b60b5587e66baa90115cd else 0)) else (if j < 266 then (if j = 203 then 0x9e5430068c9025770b148a257aea6d239d9 else 0) else (if j = 266 then 0xbc9031aee159e8140bc371b08a2a8b00630 else 0))) else (if j < 269 then (if j < 268 then (if j = 267 then 0xc390a2b6d657a6839bc96af11986980065f else 0) else (if j = 268 then 0xb84f913aba6f280427ab7cec7a92af00606 else 0)) else (if j < 271 then (if j = 269 then 0xb30f4172ac60a924d7a6786b0b36ad00609 else 0) else (if j = 271 then 0xbf11c15ed36225d4d3b4742e29e29b0064f else 0))))) else (if j < 446 then (if j < 290 then (if j < 288 then (if j < 287 then (if j = 286 then 0xa851e006988d6685cb528ae77afe9813dc7 else 0) else (if j = 287 then 0xb14f8046937aa7e5579682685b7abe005ea else 0)) else (if j < 289 then (if j = 288 then 0xabd28006b67f2665df6984a9dab68510dec else 0) else (if j = 289 then 0x9d10d0066292a7667f368ca3dc269d1719d else 0))) else (if j < 444 then (if j < 443 then (if j = 290 then 0xb3cf5186876f69249b9c7ee93b5ed1005de else 0) else (if j = 443 then 0xa1b417e0bdd6a0dd749b9e92171bff6d0fd else 0)) else (if j < 445 then (if j = 444 then 0x9df5d86cafe11d6e6058b20f2687ff740e6 else 0) else (if j = 445 then 0xa1b47890a7db9cad94aca3d1e693ff724f7 else 0)))) else (if j < 457 then (if j < 448 then (if j < 447 then (if j = 446 then 0xa1b368bc6fde1ddda4b79d92a6c7ff714fc else 0) else (if j = 447 then 0x9cf487acd8e2df1d44869d1016ffff73d0d else 0)) else (if j < 456 then (if j = 448 then 0x9b7518449de8dc7e047aa48fa70fff748f0 else 0) else (if j = 456 then 0x9d74588ca9e81a8d40ae9c10d6afff77d09 else 0))) else (if j < 504 then (if j < 503 then (if j = 457 then 0x9cb5d820c0dedc6dfc8ea7900747ff71cdb else 0) else (if j = 503 then 0xa571981c7fd6215cd4ed8b551737ff6b917 else 0)) else (if j < 505 then (if j = 504 then 0xa0b257f89be11f6ca4d78b13671bff71523 else 0) else (if j < 506 then (if j = 505 then 0x9ff3a7cca1da604d68b9951297b3ff6c4f7 else 0) else (if j = 506 then 0xa07417a0c9d5604d20c39452d7c7ff6b4f5 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 450 then (if j < 300 then (if j < 83 then (if j < 16 then (if j < 13 then (if j < 11 then (if j = 10 then 0x8000170e4d65e1a87a1c8be1e59a3073a55 else 0) else (if j < 12 then (if j = 11 then 0x8000174e3063626969eb8862957e3476250 else 0) else (if j = 12 then 0x8000174dd473e0697a2186a0c55e457925d else 0))) else (if j < 14 then (if j = 13 then 0x80001635d2866118c64187de85ca5378a55 else 0) else (if j < 15 then (if j = 14 then 0x800017c2866560185dd892a375662670243 else 0) else (if j = 15 then 0x8000170a19809ff8a5f68e60359a4975244 else 0)))) else (if j < 20 then (if j < 18 then (if j = 16 then 0x800018321e705cf8aa1890a235123373a59 else 0) else (if j < 19 then (if j = 18 then 0x800014c96b75ab99ee5a6e59671e937f25c else 0) else (if j = 19 then 0x80001461de7ceba9f5de6219e72e968aa50 else 0))) else (if j < 23 then (if j = 20 then 0x80001481ec71abf9461c679986fe9b85a5d else 0) else (if j < 25 then (if j = 23 then 0x8000147e158da8d8a9dc5f99576e988a653 else 0) else (if j = 25 then 0x8000159a1c7d26d939cc5f5a872a8c8be58 else 0))))) else (if j < 104 then (if j < 86 then (if j < 84 then (if j = 83 then 0x800016c67358255899fd87e325e62b71a4a else 0) else (if j < 85 then (if j = 84 then 0x800016c60a5e26d95a057fe1e6024375a4f else 0) else (if j = 85 then 0x80001796425fe52939b4872395ca3971e3d else 0))) else (if j < 87 then (if j = 86 then 0x80001872395cdff8e1fc8d23f51a2c72259 else 0) else (if j < 88 then (if j = 87 then 0x8000194629719d29519792a2460e2d72a1c else 0) else (if j = 88 then 0x800016aa1b7fe3c81df58cdee6e64373a1a else 0)))) else (if j < 110 then (if j < 106 then (if j = 104 then 0x8037e809d3f816e489ca5ee20ffd2266da3 else 0) else (if j < 108 then (if j = 106 then 0x8000159d9f7eec38c20b6c1837baa383630 else 0) else (if j = 108 then 0x800014ca207feb6921af5d9a4736a38ae4f else 0))) else (if j < 172 then (if j < 111 then (if j = 110 then 0x8000163db77ee778c615689a177a8e80a51 else 0) else (if j = 111 then 0x800015de328566d825c75e5ab74e9588a56 else 0)) else (if j < 206 then (if j = 172 then 0x800a9c2e84006b64d67b5a2a142a3e7daac else 0) else (if j = 206 then 0x8038c6095562df8ffdac4bd96601e1eaa31 else 0)))))) else (if j < 428 then (if j < 374 then (if j < 336 then (if j < 333 then (if j = 300 then 0x800016d60693411ebe3f8126d775639c1d5 else 0) else (if j < 335 then (if j = 333 then 0x8000174df38a471e2a1d83a6f7794f9b1e2 else 0) else (if j = 335 then 0x800207ae2b83401eea2884a6c755519cde0 else 0))) else (if j < 372 then (if j = 336 then 0x8007a6ba0691001ec25f816607557b95dea else 0) else (if j < 373 then (if j = 372 then 0x803bd50a2f999d4ffc5296db764ed94fe4e else 0) else (if j = 373 then 0x803fd4d20eabda9ffc649759e617174f239 else 0)))) else (if j < 424 then (if j < 375 then (if j = 374 then 0x8037a436628d1bfffc9a915b06bac159e40 else 0) else (if j < 420 then (if j = 375 then 0x803ff5926199184fb4619119d613164fe54 else 0) else (if j = 420 then 0x80001a7a2b935ce499eb9a2775cebd69551 else 0))) else (if j < 426 then (if j = 424 then 0x80001856b8876b551d2096aae702874c187 else 0) else (if j < 427 then (if j = 426 then 0x800018a6859667458d2693eb36fe7a4bd98 else 0) else (if j = 427 then 0x8000194e7ca428246d06962b96e29046d8e else 0))))) else (if j < 434 then (if j < 431 then (if j < 429 then (if j = 428 then 0x8000189a8ca4a6b3fd5393ebc6b6844cd90 else 0) else (if j < 430 then (if j = 429 then 0x800018826f85a9865d31932a4726784e59c else 0) else (if j = 430 then 0x800019425c932a25750e956aa70e8f48d90 else 0))) else (if j < 432 then (if j = 431 then 0x8000182642a4a79509698fab46ca814f1a0 else 0) else (if j < 433 then (if j = 432 then 0x800018fe39976646693190ea871e754c9a9 else 0) else (if j = 433 then 0x800018823c8f260611868f6a16f66f53da8 else 0)))) else (if j < 437 then (if j < 435 then (if j = 434 then 0x8000197e269aa6156159926a56ee844d99f else 0) else (if j < 436 then (if j = 435 then 0x800018e5ef97e6c671758de9e70a76511b1 else 0) else (if j = 436 then 0x8000186e3eb763f41d838eabf6967f4eda4 else 0))) else (if j < 439 then (if j < 438 then (if j = 437 then 0x8000181a31ae62f5a1788c6bc6ca6b501b4 else 0) else (if j = 438 then 0x800018c1f1b6235521898beb26be7a4f9b4 else 0)) else (if j < 442 then (if j = 439 then 0x8000182a08a8e41565b08baab6c270551b2 else 0) else (if j = 442 then 0x803bf47e47a7960ffc9c8f19a64f0e58e30 else 0))))))) else (if j < 638 then (if j < 539 then (if j < 511 then (if j < 453 then (if j < 451 then (if j = 450 then 0x803ff51663a356efac6f89da366b344ee38 else 0) else (if j < 452 then (if j = 451 then 0x803ff50601b0587ddd0091d9667b2c52a1a else 0) else (if j = 452 then 0x803ff5e21ca35c7e587f8f5b866f124b23e else 0))) else (if j < 454 then (if j = 453 then 0x803ff51a09a05c5d6112969956830251634 else 0) else (if j < 455 then (if j = 454 then 0x803ff5da5ca0d38cf9348b5856673057a2f else 0) else (if j = 455 then 0x803ff5e636af92cbc577875916c74757604 else 0)))) else (if j < 536 then (if j < 512 then (if j = 511 then 0x8037a5cb9b6f1ea9e4d662bff5957c5763b else 0) else (if j < 518 then (if j = 512 then 0x80386507b06d9e0be87f603ff5c57b55243 else 0) else (if j = 518 then 0x8037763b9e6e2288f0ba5d3ff5e57a57e3d else 0))) else (if j < 537 then (if j = 536 then 0x803ff19a30b3dab8dababd52e759eb65e8b else 0) else (if j < 538 then (if j = 537 then 0x80001b1e628a8e99c5537eeb3841309bda2 else 0) else (if j = 538 then 0x800019da278496697190816997fd51985ad else 0))))) else (if j < 559 then (if j < 542 then (if j < 540 then (if j = 539 then 0x800019a6079d96a93d628468e831419a9a7 else 0) else (if j < 541 then (if j = 540 then 0x800019a26c9b937905458229c86d379a59f else 0) else (if j = 541 then 0x80001911df9318e9b597846837f9579a5a9 else 0))) else (if j < 556 then (if j = 542 then 0x8000185e2a9adad91161866818254f98da8 else 0) else (if j < 557 then (if j = 556 then 0x800018ba2a861a9a09668528d7f14f991aa else 0) else (if j = 557 then 0x800018a2769113c9cd6f81a95855499b597 else 0)))) else (if j < 588 then (if j < 584 then (if j = 559 then 0x800017365498d9ca015f86282831509b199 else 0) else (if j < 587 then (if j = 584 then 0x8038045f9f84103e1caf69bff4bd835664d else 0) else (if j = 587 then 0x8034f467688e07dffcc86b7b05299f5a24d else 0))) else (if j < 636 then (if j < 618 then (if j = 588 then 0x80384453cc7596be2853613ff58d8052e50 else 0) else (if j = 618 then 0x800019220f6b99179a839dadc3e5d958e78 else 0)) else (if j < 637 then (if j = 636 then 0x8035763e214c7ff77d427c59032b8481e21 else 0) else (if j = 637 then 0x8036a6a1fa573ff7f9097c1892bbac81e21 else 0)))))) else (if j < 679 then (if j < 645 then (if j < 641 then (if j < 639 then (if j = 638 then 0x8034366a264a7ff7a92f799903df6f7e622 else 0) else (if j < 640 then (if j = 639 then 0x8034560a2044bff8054c7bd963df627f21d else 0) else (if j = 640 then 0x803626cdea4bfff8a5107798a35fa17ea21 else 0))) else (if j < 642 then (if j = 641 then 0x8036b611ee4f3ff889327d98f2f3978121d else 0) else (if j < 643 then (if j = 642 then 0x8037a6d5e943fff7e95d78d9228fb483e21 else 0) else (if j = 643 then 0x803886c5b6543ff8dd197b58925bcd8221a else 0)))) else (if j < 673 then (if j < 658 then (if j = 645 then 0x8036170e0d413ff781507698f34b9881622 else 0) else (if j < 671 then (if j = 658 then 0x803e75af17681646f6bd657ff2cd825feb2 else 0) else (if j = 671 then 0x803ff8ed7f9932d69d0c4badca71ee3f666 else 0))) else (if j < 674 then (if j = 673 then 0x80001bd6b32b6295223ab9e2c3b61f63251 else 0) else (if j < 677 then (if j = 674 then 0x800019e2bb442035aa4eb0e3b3da176525e else 0) else (if j = 677 then 0x80001b52b23120054a63b9e333a61661a60 else 0))))) else (if j < 705 then (if j < 684 then (if j < 680 then (if j = 679 then 0x80001ae28e34a1c5fe4db22293fe2563a5c else 0) else (if j < 683 then (if j = 680 then 0x80001d16871f21c4c66ebe22937a225fa60 else 0) else (if j = 683 then 0x800019b2954e9fa59664aee383c61d6526b else 0))) else (if j < 691 then (if j = 684 then 0x80001f1a5008e5347e5dbfa1c37e335f654 else 0) else (if j < 702 then (if j = 691 then 0x80001762b76514c78ea64be01a61848c27b else 0) else (if j = 702 then 0x800018da3875d5171aa14aa0da65848b67a else 0)))) else (if j < 713 then (if j < 707 then (if j = 705 then 0x80001a8dcd6e55672eb34ca0da65898a672 else 0) else (if j < 709 then (if j = 707 then 0x8035f5c61f573ff76d3c7fd892b39484221 else 0) else (if j = 709 then 0x8037f5cde254bff8454c7f58a23fb684a1d else 0))) else (if j < 715 then (if j < 714 then (if j = 713 then 0x80001e3252232483a66bbda2532e3660e60 else 0) else (if j = 714 then 0x80060ffe2205e7046249b9e114363263e37 else 0)) else (if j < 718 then (if j = 715 then 0x80001b064748a075467eb122e3aa2962e72 else 0) else (if j = 718 then 0x80001d6e0031a374a284b5a2437e396166b else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 7 oHint uHint (7+k)) 768 8 := by
  decide +kernel


theorem checked : Rows 7 8 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row007

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
