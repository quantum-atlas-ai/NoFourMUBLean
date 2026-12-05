import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row099

private def oHint (j : Nat) : Nat := (if j < 395 then (if j < 389 then (if j < 381 then (if j < 380 then (if j = 379 then 0x4d8df3798cffe2032ea0293be81adc18637 else 0) else (if j = 380 then 0x4c4e0375b2ffe1c3367e293c17eae31ca28 else 0)) else (if j < 382 then (if j = 381 then 0x510d03d1c8ffe411aa8b26fe27bebd21a2d else 0) else (if j < 383 then (if j = 382 then 0x56cb2321cffc5eb2f2c42a7ff7f69c1324f else 0) else (if j = 383 then 0x50ccc371eeffe1b26e7629fdf7aecb20621 else 0)))) else (if j < 392 then (if j < 390 then (if j = 389 then 0x4990a33182ffe0746e893177385b1c18612 else 0) else (if j < 391 then (if j = 390 then 0x4b4e72f196ffdfc4868a317938471416607 else 0) else (if j = 391 then 0x4b8fc34dc5ffe342ee712df948070620a0a else 0))) else (if j < 393 then (if j = 392 then 0x4ad0d2cd9dffe264168136b5b86f381c5e5 else 0) else (if j < 394 then (if j = 393 then 0x4a50237d9fffe4b34a5d3177383b30235db else 0) else (if j = 394 then 0x4f8bd32173ffe0e3babf2a7d285ae310227 else 0))))) else (if j < 640 then (if j < 636 then (if j < 396 then (if j = 395 then 0x500e23418fffe2d2faad2eba484ef818214 else 0) else (if j < 397 then (if j = 396 then 0x4f8d128dbeffddb436b02f3be82ee91022f else 0) else (if j = 397 then 0x478ae2fdf7ffe2e2ce6122bf77bb1b14601 else 0))) else (if j < 637 then (if j = 636 then 0x51b19e969257005ac9d970b5c005f475aee else 0) else (if j < 638 then (if j = 637 then 0x51ed1d2e7e6dc01a2e146b31e13e0a71af3 else 0) else (if j = 638 then 0x60b49f96a740071c092685734005b786abb else 0)))) else (if j < 644 then (if j < 642 then (if j = 640 then 0x51eeade2af5f001b0dbb6eb1e0f5fc732fd else 0) else (if j < 643 then (if j = 642 then 0x4f6c3c9a806d8019b6526731f17a1a6def6 else 0) else (if j = 643 then 0x4de97bd67c7940193e7361eff20a256bb09 else 0))) else (if j < 645 then (if j = 644 then 0x50a8db827d7d00192281642ed26e266baf7 else 0) else (if j < 708 then (if j = 645 then 0x56b2bec6a45000bb71ab7af41005e8792dd else 0) else (if j = 708 then 0x5366fafa67820019269f65ed32be2b726da else 0))))))

private def uHint (j : Nat) : Nat := (if j < 297 then (if j < 215 then (if j < 144 then (if j < 127 then (if j < 122 then (if j < 114 then (if j = 113 then 0x803ff2ab2418a569bef14336b416307ea36 else 0) else (if j = 114 then 0x803ff2174e1fae795e58457524021f80a54 else 0)) else (if j < 124 then (if j = 122 then 0x803d7456f30069ca4eb0467454962a8122e else 0) else (if j = 124 then 0x803ff2df5e22a87a6629433563da327ee58 else 0))) else (if j < 140 then (if j < 130 then (if j = 127 then 0x803ff3c38b10a8b8d66e4375240e327ea50 else 0) else (if j = 130 then 0x8000148e6e54e37a02675aa6e5b2529b5fc else 0)) else (if j < 142 then (if j = 140 then 0x8000189a6d8ed8488589862717edf2645f8 else 0) else (if j < 143 then (if j = 142 then 0x800016e6469d94081e4182266be50a4da60 else 0) else (if j = 143 then 0x800016022b9194795e7581668c28f649e71 else 0))))) else (if j < 188 then (if j < 151 then (if j < 146 then (if j = 144 then 0x800018e65688d59801f487e80829f158a02 else 0) else (if j = 146 then 0x8000187e5a9696f79dd587a7f83dee5c9f3 else 0)) else (if j < 160 then (if j = 151 then 0x8000174e0d96d458c65284a5dbed0f4b261 else 0) else (if j < 166 then (if j = 160 then 0x8000154e845862094a585aa735e24598e02 else 0) else (if j = 166 then 0x80001ad694235f17126d71a6160e0488a2c else 0)))) else (if j < 200 then (if j < 197 then (if j = 188 then 0x803ffa5a8a3464b65e31ae511bad7736704 else 0) else (if j = 197 then 0x8000154e3ca597f8f21d7ee62c34f253a60 else 0)) else (if j < 204 then (if j = 200 then 0x800015a5fa985a096e4480e5cc10f750a6b else 0) else (if j < 205 then (if j = 204 then 0x800015ba0f85d3daf27c82664c64eb47e72 else 0) else (if j = 205 then 0x8000176260924fd94a2d84e6dbe90d4b253 else 0)))))) else (if j < 246 then (if j < 224 then (if j < 220 then (if j < 219 then (if j = 215 then 0x80001b4e666d1b686d3e7e9d966a25a75cf else 0) else (if j = 219 then 0x80001b22427c9987ad7f831d669a1fa35c9 else 0)) else (if j < 222 then (if j = 220 then 0x80001bf684699de7bd0782dde64a2aa61be else 0) else (if j < 223 then (if j = 222 then 0x8000199eac4de3687d5f769e263e28a75eb else 0) else (if j = 223 then 0x80001ae2a94b5d18f95f775d965a1bac1e7 else 0)))) else (if j < 227 then (if j < 226 then (if j = 224 then 0x80001afa7d5e1838c9957add268613a99e7 else 0) else (if j = 226 then 0x80001ae2cf52dd788d2f7ade360621aade0 else 0)) else (if j < 228 then (if j = 227 then 0x80001b5ab263d8d84148809e15de22ac1d1 else 0) else (if j < 245 then (if j = 228 then 0x80001aa6815aa017a57e7d1d866e20a61dc else 0) else (if j = 245 then 0x80001cb67c171ed6467571e6b631f086635 else 0))))) else (if j < 263 then (if j < 255 then (if j < 250 then (if j = 246 then 0x80001bd6ce0c9fc63a78752615e1f48863b else 0) else (if j = 250 then 0x80001b427325a107423f70a4e642018c22a else 0)) else (if j < 256 then (if j = 255 then 0x80001c9607292386ea356da526aa038a61e else 0) else (if j < 258 then (if j = 256 then 0x80001d5603261f56567d6f66f68df784228 else 0) else (if j = 258 then 0x80001e6dd80f62c67a7b6f666695fe86a1d else 0)))) else (if j < 293 then (if j < 292 then (if j = 263 then 0x80067ffdcf02e32586887525b6ede283a25 else 0) else (if j = 292 then 0x803ffbd5818c63ea4c893228293e254931b else 0)) else (if j < 294 then (if j = 293 then 0x800019f53299d228f68aa1980a60f979688 else 0) else (if j < 295 then (if j = 294 then 0x80001a117a9c19b6f2399fd89a39247e656 else 0) else (if j = 295 then 0x800019e5689d9e1719fd9d597a012983248 else 0))))))) else (if j < 544 then (if j < 332 then (if j < 301 then (if j < 299 then (if j < 298 then (if j = 297 then 0x80001981a3a7a016a9b09b99ca353d82e2e else 0) else (if j = 298 then 0x800019696aa2d7b83e269d192a79177ca5c else 0)) else (if j < 300 then (if j = 299 then 0x800019997799101932739f980a69127867a else 0) else (if j = 300 then 0x800019113a9f446ba6d8a1977ab4e9716aa else 0))) else (if j < 303 then (if j < 302 then (if j = 301 then 0x8000195d7e9899f78a479c198a2d2a7ce57 else 0) else (if j = 302 then 0x800019b95d928cc9bab1a0d79a590375299 else 0)) else (if j < 305 then (if j = 303 then 0x800019e1768d57b8065e9e58b9fd247d26b else 0) else (if j < 306 then (if j = 305 then 0x800018cd73981099c2819b58da55187727f else 0) else (if j = 306 then 0x8008c8416c9c401cfed799193a092670e9d else 0))))) else (if j < 512 then (if j < 335 then (if j < 333 then (if j = 332 then 0x800019c58294d6d8a6209e189a05257ea65 else 0) else (if j = 333 then 0x8000192d4a9c4d1a9a839e584a610077e8f else 0)) else (if j < 336 then (if j = 335 then 0x8000195d6595847baebea0572a50fd742ab else 0) else (if j < 511 then (if j = 336 then 0x80001891599f40fc9ad39dd79a94fa72aa6 else 0) else (if j = 511 then 0x800018d5fc582bb90d6f93a0e706a68013e else 0)))) else (if j < 520 then (if j < 518 then (if j = 512 then 0x800017d63156afeaecc593a19702a580935 else 0) else (if j = 518 then 0x8000192de05972a7596e912006d6be81145 else 0)) else (if j < 523 then (if j = 520 then 0x8031b3abff82d9d9891a8f6ef95d985d57f else 0) else (if j < 524 then (if j = 523 then 0x8034239fff7f1c49391a917169bd7e5a55e else 0) else (if j = 524 then 0x80349387ff8e9d889cf391713991775b16f else 0)))))) else (if j < 573 then (if j < 566 then (if j < 549 then (if j < 547 then (if j = 544 then 0x803ffbf5a6895457e1f9406598bad98c569 else 0) else (if j = 547 then 0x803ffe12187fcbf5b6373f26993ed488556 else 0)) else (if j < 550 then (if j = 549 then 0x803ffcce028f4e3696054326d8ced39193b else 0) else (if j < 565 then (if j = 550 then 0x803ffcfdfc8288078a58412698e6ee8754f else 0) else (if j = 565 then 0x80001642e19b1c880d554b9d59b1e0752d4 else 0)))) else (if j < 568 then (if j < 567 then (if j = 566 then 0x80001552fc92da68f17e4c5cf999d876ae0 else 0) else (if j = 567 then 0x800016c3289ad5f841484a1c19c1df75ae7 else 0)) else (if j < 569 then (if j = 568 then 0x800015b337a19998312b459d59d1de742ea else 0) else (if j < 571 then (if j = 569 then 0x80001623039ad6f889754b5c19a5da796e0 else 0) else (if j = 571 then 0x800015ced1a71c27d167495d29c1e0786d0 else 0))))) else (if j < 599 then (if j < 586 then (if j < 574 then (if j = 573 then 0x8000166adeaa9c870d50489d39dde3756d3 else 0) else (if j = 574 then 0x800015eb039fdb678d65499d6995e374ae1 else 0)) else (if j < 588 then (if j = 586 then 0x800018120b58eb1c64c396a17702a38052d else 0) else (if j < 591 then (if j = 588 then 0x8000172e4357ad8dac4e9661e6f6a382125 else 0) else (if j = 591 then 0x800018c9dc55f339f8e993a066bac083932 else 0)))) else (if j < 685 then (if j < 682 then (if j = 599 then 0x8036245fff825c38ccfa93b23a2d6a56d4e else 0) else (if j = 682 then 0x8038b27b384c979ef9b67f9197199dffd90 else 0)) else (if j < 731 then (if j = 685 then 0x803893b2fd45976eddc97e51872195ffd9b else 0) else (if j < 740 then (if j = 731 then 0x803ffb30d3599fed7da082516734f7f9e3b else 0) else (if j = 740 then 0x803ff205c0bc1a6f7949775146590dfee75 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 99 oHint uHint (99+k)) 672 12 := by
  decide +kernel


theorem checked : Rows 99 100 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row099

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
