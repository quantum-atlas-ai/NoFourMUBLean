import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row061

private def oHint (j : Nat) : Nat := (if j < 161 then (if j < 153 then (if j < 143 then (if j < 130 then (if j = 129 then 0x6576b36a53fff0b2c11d0b69e9bf0266233 else 0) else (if j < 142 then (if j = 130 then 0x557562d279ffee71a58a04adf812d07b257 else 0) else (if j = 142 then 0x7c497d85e5298df6a3b47e3ff38cbb8f635 else 0))) else (if j < 151 then (if j = 143 then 0x74484e81c41b4df703bb817ff34c9ca5dfe else 0) else (if j < 152 then (if j = 151 then 0x81c95d89b4294bd763d8837ff3ccb791e0b else 0) else (if j = 152 then 0x5374146272ffee10758000ae17f2a97c291 else 0)))) else (if j < 156 then (if j < 154 then (if j = 153 then 0x5d75e43e48fff120957a036b494ed775a47 else 0) else (if j < 155 then (if j = 154 then 0x583005ba3aeaac7005ee122c07f28883e6c else 0) else (if j = 155 then 0x562e461a53e16b6005f2192a978a6486a9b else 0))) else (if j < 158 then (if j = 156 then 0x5728976e20c4a6a006902cea66ba2c9128e else 0) else (if j < 160 then (if j = 158 then 0x506f653a65e7eb10060412ac970e6a89ea0 else 0) else (if j = 160 then 0x5c7563de3efff0e0ed8a066b7916f776a22 else 0))))) else (if j < 198 then (if j < 164 then (if j < 162 then (if j = 161 then 0x55abf64e4bdaaaa00613202a2742658968a else 0) else (if j < 163 then (if j = 162 then 0x57ad55fe3cdaebb006261eea579a728a666 else 0) else (if j = 163 then 0x5429b6de44c827c0066f292a169e31916a4 else 0))) else (if j < 196 then (if j = 164 then 0x5869476235c72800065c2aa9370a3b8de95 else 0) else (if j < 197 then (if j = 196 then 0x804aacfdf2364b773b947b7ff3e4ef8521f else 0) else (if j = 197 then 0x7d894cf9e22f10e66b9f7ebff39cc18aa3c else 0)))) else (if j < 201 then (if j < 199 then (if j = 198 then 0x840abc9212320ff6678c7b3ff420df83e26 else 0) else (if j < 200 then (if j = 199 then 0x7b48fd79de28cfa6f7937f3ff3c4c298df5 else 0) else (if j = 200 then 0x7f086d69bc23d1468fcb84bff3bc9897a12 else 0))) else (if j < 205 then (if j < 204 then (if j = 201 then 0x7b099e01fe1f8d16ff9e7dbff3c8be9d5ed else 0) else (if j = 204 then 0x77c83e9da21b4bb7ebc1853ff398a6ac5b9 else 0)) else (if j < 206 then (if j = 205 then 0x834aad49f02d8ab743b47dfff410da8be03 else 0) else (if j = 206 then 0x8a0acc1dd93c0f47039c803ff464e382a02 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 426 then (if j < 316 then (if j < 296 then (if j < 253 then (if j < 228 then (if j < 226 then (if j = 222 then 0x8000180ad165e836018d9157c60e2465f02 else 0) else (if j = 226 then 0x80001932fe6a6345e159945895b2166730a else 0)) else (if j < 241 then (if j = 228 then 0x800018a2da6b2684edaa91d6d61e3163b09 else 0) else (if j < 251 then (if j = 241 then 0x8038957146841c4743b76e13d5bde86cfff else 0) else (if j = 251 then 0x803eb0072b87376699977ad23b0fd74b527 else 0)))) else (if j < 293 then (if j < 259 then (if j = 253 then 0x8037564801e76d679e127fd51aeb6f43d76 else 0) else (if j < 260 then (if j = 259 then 0x803fc0f193d535a709c27e10cb87ff39d33 else 0) else (if j = 260 then 0x803e75ac91c4b4c62619818fab4fff39948 else 0))) else (if j < 294 then (if j = 293 then 0x800017e10eaca5d845db9ed46931a646332 else 0) else (if j < 295 then (if j = 294 then 0x8000180550a8a60799c79cd4c939ab4bf17 else 0) else (if j = 295 then 0x800017a529aba8f875929c547909a74c72c else 0))))) else (if j < 302 then (if j < 299 then (if j < 297 then (if j = 296 then 0x8000176967a76907f5939954990db451314 else 0) else (if j < 298 then (if j = 297 then 0x800017415eade8d8916899d3b925a950f26 else 0) else (if j = 298 then 0x800016fd29b1a7491d959c131939a54bb3c else 0))) else (if j < 300 then (if j = 299 then 0x8000176960a621d91dcb9a94291db34d724 else 0) else (if j < 301 then (if j = 300 then 0x800017112dad5f19d1f59bd3a92db348737 else 0) else (if j = 301 then 0x800017014ea6e6d875cc9b140919b54c727 else 0)))) else (if j < 305 then (if j < 303 then (if j = 302 then 0x800017ad56a121787e069bd4f911b84ab1b else 0) else (if j < 304 then (if j = 303 then 0x800017a9629c650879d59a5538edb84df19 else 0) else (if j = 304 then 0x800017419b9ba4c91d919594d8e1bf55710 else 0))) else (if j < 306 then (if j = 305 then 0x800016215ea5a29a25d0985358f5bd4e336 else 0) else (if j < 307 then (if j = 306 then 0x8000167d43aed5abb21f98d3d8f5c04b337 else 0) else (if j = 307 then 0x800015f9caad964e81008ed6a8c1ea556eb else 0)))))) else (if j < 353 then (if j < 336 then (if j < 333 then (if j < 319 then (if j = 316 then 0x80001705ac8ce586ca52781bc90225a2975 else 0) else (if j < 332 then (if j = 319 then 0x800014b22891d62cedcb755cc8de17b0151 else 0) else (if j = 332 then 0x8000176d6aa0e429a98b97d4a8d9b251728 else 0))) else (if j < 334 then (if j = 333 then 0x800016a132ac620ad1a0995368edae4d748 else 0) else (if j < 335 then (if j = 334 then 0x8000163d6a9f64ca99969693a8b5bd51f3a else 0) else (if j = 335 then 0x800017116ca21c7ab9d397d478d1bb4f72e else 0)))) else (if j < 349 then (if j < 337 then (if j = 336 then 0x800015d95cabd92c9dc89592e8ddbc51745 else 0) else (if j < 348 then (if j = 337 then 0x800016a187a0e2ba8180901468c1c058f26 else 0) else (if j = 348 then 0x8007f55e11a2d39ffcd588d8d851e8662bc else 0))) else (if j < 350 then (if j = 349 then 0x800c952e269b58affc978659d825e46d6a9 else 0) else (if j < 351 then (if j = 350 then 0x8000157dfba05f0e948e8e963881e457f00 else 0) else (if j = 351 then 0x800015c20198243d90848fd56881e158b08 else 0))))) else (if j < 415 then (if j < 397 then (if j < 385 then (if j = 353 then 0x8000155dd399e7dbb50290138885df55b33 else 0) else (if j < 387 then (if j = 385 then 0x80001a563775e1c631a8a2dd59156f6ba3e else 0) else (if j = 387 then 0x80001a4e457cdf470175a39eb9195c6ce33 else 0))) else (if j < 413 then (if j = 397 then 0x8000193e776363956a1d9b6778618053a33 else 0) else (if j < 414 then (if j = 413 then 0x800019064e921c0546168b65491581751e5 else 0) else (if j = 414 then 0x800018ae127e642755ae83229909cf811b5 else 0)))) else (if j < 423 then (if j < 420 then (if j = 415 then 0x800019462b8124b7016f7ee2f901df815b1 else 0) else (if j < 421 then (if j = 420 then 0x800016b147a115a6838d609b787641bd573 else 0) else (if j = 421 then 0x80001579919c049b2b905c5be8463ec915c else 0))) else (if j < 424 then (if j = 423 then 0x8034178fff60a10555368b73a859706cd5e else 0) else (if j < 425 then (if j = 424 then 0x8033d6bbff5962e569668cb4386d6a6d550 else 0) else (if j = 425 then 0x8034e79fff5ba075f5258bb588656167562 else 0))))))) else (if j < 581 then (if j < 456 then (if j < 443 then (if j < 428 then (if j < 427 then (if j = 426 then 0x8035a75fff5ddff5f9358f75d8656a68d40 else 0) else (if j = 427 then 0x803597cbff66200551228ff5985d6269548 else 0)) else (if j < 429 then (if j = 428 then 0x8034f773ff60a134a9648f74a8616a6ed3a else 0) else (if j < 436 then (if j = 429 then 0x803556efff55211665488eb678796366944 else 0) else (if j = 436 then 0x8037478bff679f24c15d947718695e6b518 else 0)))) else (if j < 446 then (if j < 444 then (if j = 443 then 0x803a3ffdd078d9661937f6d8c8755146213 else 0) else (if j < 445 then (if j = 444 then 0x8038bffde285d6e63111ed1998456346a23 else 0) else (if j = 445 then 0x803a1ffdea80d525c155f25908556146e14 else 0))) else (if j < 447 then (if j = 446 then 0x80387ffda679d7f6a94fee19b8516443a25 else 0) else (if j < 448 then (if j = 447 then 0x80395ffdf578d6c6a518f218f8515846e21 else 0) else (if j = 448 then 0x80386ffdd67e55d69134ef59d82d6341a31 else 0))))) else (if j < 505 then (if j < 469 then (if j < 457 then (if j = 456 then 0x8038fffdf77b12f68950ee1968356845e26 else 0) else (if j < 466 then (if j = 457 then 0x8039cffdfb82d4755961f65948415f43617 else 0) else (if j = 466 then 0x8000198e497762852df89a5cb9459764a52 else 0))) else (if j < 503 then (if j = 469 then 0x800019f2407fde6669b9a19dc9457968234 else 0) else (if j < 504 then (if j = 503 then 0x80396ffd876a5af6bd76f498f8895744a13 else 0) else (if j = 504 then 0x8038effdbc6b57d71958f1d918615c44a23 else 0)))) else (if j < 577 then (if j < 506 then (if j = 505 then 0x80394ffdb27458d62d69f8193861564121a else 0) else (if j < 507 then (if j = 506 then 0x803aeffde874d7953d81fe1878755044203 else 0) else (if j = 507 then 0x803abffe245e14e6258ef25a48295e4b1fe else 0))) else (if j < 579 then (if j = 577 then 0x803ff80e532e861ea2deaa66044031c12b4 else 0) else (if j < 580 then (if j = 579 then 0x803ff73a7d3f012e430faea4742c45c36a4 else 0) else (if j = 580 then 0x803dd76e533c401f0715a4a494946ec268b else 0)))))) else (if j < 658 then (if j < 632 then (if j < 627 then (if j < 620 then (if j = 581 then 0x803f77f24e4a001f42b2aaa4e40c49bd2c9 else 0) else (if j < 626 then (if j = 620 then 0x800019bd9957e2b80a77b01035ba468267f else 0) else (if j = 626 then 0x80001a2d265ae598e25bb30fb57a517e690 else 0))) else (if j < 630 then (if j = 627 then 0x80001a29425f220a520ab24f95e65b7ba7c else 0) else (if j < 631 then (if j = 630 then 0x80001a012a50649846c2a590d502628e680 else 0) else (if j = 631 then 0x80001b111234e849ce66a84f34ea738e286 else 0)))) else (if j < 635 then (if j < 633 then (if j = 632 then 0x8000187549655ea9e2a6a1d2258a5c8b66b else 0) else (if j < 634 then (if j = 633 then 0x80001a39586ce328be04a6d196da567a259 else 0) else (if j = 634 then 0x80001afd8166a1880a09a6912706597ae4e else 0))) else (if j < 647 then (if j = 635 then 0x80001bbcff6864780626abd026da6475e5e else 0) else (if j < 648 then (if j = 647 then 0x803ff74e4a37c5ff3acead65940c2cbd6cf else 0) else (if j = 648 then 0x803d26aa4447401f8b09a624247873be69f else 0))))) else (if j < 711 then (if j < 691 then (if j < 689 then (if j = 658 then 0x8039f539f25fd13ffe2a91a6143cb6c4e83 else 0) else (if j < 690 then (if j = 689 then 0x80001c1d296d61b871e4ac502706567c247 else 0) else (if j = 690 then 0x80001ab91a77a2686a1aac11c6b24e7765d else 0))) else (if j < 692 then (if j = 691 then 0x80001a916f6f6067c238a85226ce5177e5b else 0) else (if j < 697 then (if j = 692 then 0x80001c30f9711ef88a24b21076d64578656 else 0) else (if j = 697 then 0x80001c5d0c5da0889238ab5026d65b7b255 else 0)))) else (if j < 765 then (if j < 763 then (if j = 711 then 0x803ffce15a562564a695733077451d86e26 else 0) else (if j < 764 then (if j = 763 then 0x803fffdde615a6d4025d6b6eb7dd318622c else 0) else (if j = 764 then 0x8036cfb235006464ba6a6d2a87f57c87213 else 0))) else (if j < 769 then (if j = 765 then 0x80343fea3a006604be396da848358b88e0d else 0) else (if j < 775 then (if j = 769 then 0x803ffefda928a24452bf6db097693189615 else 0) else (if j = 775 then 0x803ffde1b74b6433b6726fee67911b8ee23 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 61 oHint uHint (61+k)) 720 2 := by
  decide +kernel


theorem checked : Rows 61 62 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row061

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
