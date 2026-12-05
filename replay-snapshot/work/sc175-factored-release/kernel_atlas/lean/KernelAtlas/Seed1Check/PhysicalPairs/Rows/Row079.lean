import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row079

private def oHint (j : Nat) : Nat := (if j < 290 then (if j < 269 then (if j < 266 then (if j < 202 then (if j = 195 then 0xd09530073269a094dfdd726fa96a7d0be49 else 0) else (if j < 203 then (if j = 202 then 0xbb141006d48361f5bb888428ca7e9e17dd9 else 0) else (if j = 203 then 0xb0577006c48e6116df3487a729e676299e7 else 0))) else (if j < 267 then (if j = 266 then 0xd715919327596173c7ff65b3592a7f0ca4f else 0) else (if j < 268 then (if j = 267 then 0xde5622af2554603357ff5db39896870be8b else 0) else (if j = 268 then 0xd85430e3196a61939bff73b0396ab603a26 else 0)))) else (if j < 287 then (if j < 271 then (if j = 269 then 0xd313811f065be27453ff6d2e7a42b703a25 else 0) else (if j < 286 then (if j = 271 then 0xdd96d107345b5fc46bff677138fe9404282 else 0) else (if j = 286 then 0xbed62006db8b21158780876a19b6a21a9d7 else 0))) else (if j < 288 then (if j = 287 then 0xcfd3f006f1752174e7e17b6b6a46cd03207 else 0) else (if j < 289 then (if j = 288 then 0xc1d70006f47da0e5af967e6c49968619e00 else 0) else (if j = 289 then 0xb3546006a09161c6376a8a663aeab41d1a1 else 0))))) else (if j < 448 then (if j < 445 then (if j < 443 then (if j = 290 then 0xd4d3c122e369e293fffe75ad0a46e9005f5 else 0) else (if j < 444 then (if j = 443 then 0xa032968cffeb207bf8c1810fb89fff75911 else 0) else (if j = 444 then 0x9d73d6e8f5f51d8cc8888fcda833ff79104 else 0))) else (if j < 446 then (if j = 445 then 0xa132e730eef11c7bf4d2824fe83fff79911 else 0) else (if j < 447 then (if j = 446 then 0xa0b29768adf1ddcc64d08210685bff76d0e else 0) else (if j = 447 then 0x9bb356610df75f0be8a8808df88fff7a51f else 0)))) else (if j < 503 then (if j < 456 then (if j = 448 then 0x99f446f0d0fc1cdcd8958a4d98abff790fd else 0) else (if j < 457 then (if j = 456 then 0x9cf39748defd5aabf4c87ecec85bff7d11c else 0) else (if j = 457 then 0x9bf466c8fff3dc9c70b1878e18f3ff788f0 else 0))) else (if j < 505 then (if j < 504 then (if j = 503 then 0xa3f126f0baea60eba4ff739228b3ff73d21 else 0) else (if j = 504 then 0x9fb216d4cbf5df3b8ce7735088afff7852b else 0)) else (if j < 506 then (if j = 505 then 0x9e72f698d8eea03c30cf7c4fe93bff74100 else 0) else (if j = 506 then 0x9ef3267504eb1fdbb4de7950094bff75500 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 450 then (if j < 305 then (if j < 172 then (if j < 86 then (if j < 84 then (if j = 83 then 0x800015f2705e66b8b9fe7ddd581a2e819fe else 0) else (if j < 85 then (if j = 84 then 0x800015ee0c63e839760676dc581a4584209 else 0) else (if j = 85 then 0x800016c24365e6794db87d9e17d63e80df8 else 0))) else (if j < 106 then (if j < 104 then (if j = 86 then 0x800017b236636168e9fd821e67522b81e10 else 0) else (if j = 104 then 0x8037d801d3f0577489e1655f6ffd3675168 else 0)) else (if j < 110 then (if j = 106 then 0x80001511b383eb7906026497983a9a8ea14 else 0) else (if j = 110 then 0x800015edce8426c8f5fe6057c8f27391e0e else 0)))) else (if j < 264 then (if j < 248 then (if j < 206 then (if j = 172 then 0x8004eb7281006c95467e4fe7c54a288aa93 else 0) else (if j = 206 then 0x803926354f5d9fdffdb24e570851a4ea9f4 else 0)) else (if j < 262 then (if j = 248 then 0x803ffddc82b6671744f0d285faee57a40c1 else 0) else (if j = 262 then 0x803fff58ab8ce8e66127d106bb424f9e4bf else 0))) else (if j < 298 then (if j < 293 then (if j = 264 then 0x8038cffd5b5de493a1fac90e6a1e4b8d0f1 else 0) else (if j = 293 then 0x8000182df9860e6bfe0581e4f96139a2987 else 0)) else (if j < 299 then (if j = 298 then 0x8000179dff908fab86047f65999d419dd82 else 0) else (if j = 299 then 0x8000180a2b87c75c9a217fa6098132a257d else 0))))) else (if j < 372 then (if j < 334 then (if j < 332 then (if j = 305 then 0x800016c6128c48fd06427fa6194d43a157e else 0) else (if j < 333 then (if j = 332 then 0x800018ba2178cdbc3dea83e6193d21a0d97 else 0) else (if j = 333 then 0x80001775f08c85be1a2781a5e94126a458b else 0))) else (if j < 363 then (if j < 337 then (if j = 334 then 0x800017ba0c7bceec860d836619152fa0596 else 0) else (if j = 337 then 0x8000182a37834d1c11e38267292d2f9c194 else 0)) else (if j < 366 then (if j = 363 then 0x8000154a4f7224aa29c26e18b999cb9be1d else 0) else (if j = 366 then 0x8000174e175f621a81d874160931daa5217 else 0)))) else (if j < 415 then (if j < 374 then (if j < 373 then (if j = 372 then 0x803e24922a975c3ffc909e54e88ab65fdeb else 0) else (if j = 373 then 0x803ff4760ba7d91f94c29e139886e4625c9 else 0)) else (if j < 375 then (if j = 374 then 0x803973d2608b9a9ffcd2981548b2a3679e7 else 0) else (if j = 375 then 0x803ff54a5c9496df1cc9975328a6dc649e2 else 0))) else (if j < 428 then (if j < 420 then (if j = 415 then 0x803ff481c098ddd8bebbd01f86de378a4b9 else 0) else (if j = 420 then 0x80001a86218f1dc4b1f198e5d6c6a474522 else 0)) else (if j < 442 then (if j = 428 then 0x800018a6949ce7541d559127889a6a5d93f else 0) else (if j = 442 then 0x803ce40e47a5546ffcdc965378aee469dc2 else 0)))))) else (if j < 694 then (if j < 635 then (if j < 455 then (if j < 451 then (if j = 450 then 0x803ff4c6609f553f40ce90d3691efa645be else 0) else (if j < 454 then (if j = 451 then 0x803ff49a03abd71d9553991348e6f765da8 else 0) else (if j = 454 then 0x803ff5765c9c122ca58b92d208eef76b1bc else 0))) else (if j < 536 then (if j < 512 then (if j = 455 then 0x803ff56e3daa11bb99c08f5309470f6a98e else 0) else (if j = 512 then 0x803a54bfdf67a08b6c70517ff77d3f63a10 else 0)) else (if j < 634 then (if j = 536 then 0x803ff066abaf9b7896a2bfd55686175ca87 else 0) else (if j = 634 then 0x800018eec052d676f28d531cfcd93694a1c else 0)))) else (if j < 690 then (if j < 688 then (if j < 671 then (if j = 635 then 0x800018fe8956d8c7228054dd2c993c93621 else 0) else (if j = 671 then 0x803ff925889ff17680f73ba7cc55cd5be3d else 0)) else (if j < 689 then (if j = 688 then 0x80001a56755a99264e62551ddcdd399160f else 0) else (if j = 689 then 0x800018ba8f6196278e71509cfcb54595e1c else 0))) else (if j < 692 then (if j < 691 then (if j = 690 then 0x800016fe8175153836884c1c9c5d4a99e36 else 0) else (if j = 691 then 0x800017a6c96193877aa84c1c6cd93498e32 else 0)) else (if j < 693 then (if j = 692 then 0x8000177a8e72d1086e98469c3cc1469be35 else 0) else (if j = 693 then 0x8000197e556117277275511d2cb94594e1b else 0))))) else (if j < 702 then (if j < 698 then (if j < 696 then (if j = 694 then 0x80001a423e6519567669541dfcb13f91e16 else 0) else (if j < 697 then (if j = 696 then 0x8000185e8c6895a72a924d9d1cc53696e2f else 0) else (if j = 697 then 0x800018a697599397e2a24e1c6cc53f95632 else 0))) else (if j < 700 then (if j < 699 then (if j = 698 then 0x80001b5a444bd7d6aa8b549d3d0d3691a13 else 0) else (if j = 699 then 0x8000196e2f65d6776a9a4f5d1cad3b95e2e else 0)) else (if j < 701 then (if j = 700 then 0x80001b42036017e6b27f525dcce5439260f else 0) else (if j = 701 then 0x80001c7db7625aa5ca81581e6cad3c8ea12 else 0)))) else (if j < 706 then (if j < 704 then (if j < 703 then (if j = 702 then 0x8000192252709436fe9e4a9d7ce13596a30 else 0) else (if j = 703 then 0x80001885fd7f14e7fe964a9d5c5d4c98a37 else 0)) else (if j < 705 then (if j = 704 then 0x80001acdf67097966e80509e4cbd4592a15 else 0) else (if j = 705 then 0x80001b09dd67d48712b34d9d6ce13d94e25 else 0))) else (if j < 747 then (if j < 745 then (if j = 706 then 0x80001ef9355ed9e4eeb5581ebce53e8d604 else 0) else (if j = 745 then 0x80001b3984789606dab34ede3c814894227 else 0)) else (if j < 748 then (if j = 747 then 0x80009ffcb75fd86572e5585e9c85478de13 else 0) else (if j = 748 then 0x80001f28ec63da551acd581f1c71528d206 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 79 oHint uHint (79+k)) 688 16 := by
  decide +kernel


theorem checked : Rows 79 80 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row079

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
