import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row027

private def oHint (j : Nat) : Nat := (if j < 621 then (if j < 575 then (if j < 465 then (if j < 462 then (if j < 458 then (if j = 440 then 0xb3a252970d909f7566be78b9374e130069f else 0) else (if j = 458 then 0xbf251c018003a7dc2dfba56e5778019ee2c else 0)) else (if j < 464 then (if j = 462 then 0xbee45b29910068ac5216a82c77f001a2a12 else 0) else (if j = 464 then 0xbb650b359e00689b7e3b9f2da7c407a162e else 0))) else (if j < 508 then (if j < 500 then (if j = 465 then 0xbae65afd8c0369cb424c9fed37dc01a222e else 0) else (if j = 500 then 0xc2e86da85dffcd14e63ecb540e4c9b2bab3 else 0)) else (if j < 509 then (if j = 508 then 0xbfa4dbd99f02e7abca07a2ee57a8019ea2b else 0) else (if j = 509 then 0xb7a52b119a00699b46469c6cd7cc219de38 else 0)))) else (if j < 581 then (if j < 577 then (if j < 576 then (if j = 575 then 0x2bd096d088fad9a7d64a2e841b4184ffec4 else 0) else (if j = 576 then 0x319055ecd3f5dbe8e9e33903ab3d97ffe8c else 0)) else (if j < 578 then (if j = 577 then 0x3d9077109ce95ba8ca1036086b156affe83 else 0) else (if j = 578 then 0x3b0f076c9af35a77364e2fc5fbcd65ffe9d else 0))) else (if j < 619 then (if j < 582 then (if j = 581 then 0x3bcf2674caec1ca905df36064b7986ffe6e else 0) else (if j = 582 then 0x430eb7d079e718d822642d896bb158ffe81 else 0)) else (if j < 620 then (if j = 619 then 0xb2eaa139d6a5ec78564862b579463b00691 else 0) else (if j = 620 then 0xb5aab129baaa6f18363362f479c64200678 else 0))))) else (if j < 629 then (if j < 625 then (if j < 623 then (if j < 622 then (if j = 621 then 0xb3ac81a9bcb0aca7ea325d76f9163c00698 else 0) else (if j = 622 then 0xadec1125c6a1ebf87e7065b5489e4a006a4 else 0)) else (if j < 624 then (if j = 623 then 0xad6c00d5e19e2a68c27f65b528b237006b2 else 0) else (if j = 624 then 0xafead139b79dadc8ae626633b9565300683 else 0))) else (if j < 627 then (if j < 626 then (if j = 625 then 0xababb0c9b49aac69268568f338ea4f006a0 else 0) else (if j = 626 then 0xafad61899babac08765561354902490069c else 0)) else (if j < 628 then (if j = 627 then 0xaf2ca1b19da7ad084659627508fe5c0068b else 0) else (if j = 628 then 0xa7edb181b79f28c8de8d6435482e48006c9 else 0)))) else (if j < 649 then (if j < 646 then (if j < 632 then (if j = 629 then 0xaaac014da79c2c58d284683398ba6300697 else 0) else (if j = 632 then 0xb2ab8139f49fe7e7f2a962f33a1a3c0067c else 0)) else (if j < 647 then (if j = 646 then 0x308dc6d055f55aa8665e2c45eb5579ffeb5 else 0) else (if j = 647 then 0x3fcfe614d6e91d99d1b63f478b0576ffe61 else 0))) else (if j < 651 then (if j < 650 then (if j = 649 then 0x4bcea5d50ee31eca856642080b9169ffe34 else 0) else (if j = 650 then 0x42cd870c7ae91ba9062533090b715effe7a else 0)) else (if j < 654 then (if j = 651 then 0x3fcbf75c73f398d78e7a2bc68c3958ffe97 else 0) else (if j = 654 then 0x430bb650c6f09c08e9eb34c59c2571ffe6a else 0))))))

private def uHint (j : Nat) : Nat := (if j < 328 then (if j < 142 then (if j < 118 then (if j < 113 then (if j < 72 then (if j < 70 then (if j = 67 then 0x80001a0a6b5c9c279df969662781e67da40 else 0) else (if j = 70 then 0x8000156a59a2d1f95a4b5a26a7f9cd7da6e else 0)) else (if j < 75 then (if j = 72 then 0x80001ada6c42df2742126d25a77dd08123f else 0) else (if j < 112 then (if j = 75 then 0x800019a2895ddc06723c68a667ddb682244 else 0) else (if j = 112 then 0x80001861ccab2144ce2c9121d85a755cd9d else 0)))) else (if j < 115 then (if j < 114 then (if j = 113 then 0x80001751b0971e0692998921d82a3e6c1c1 else 0) else (if j = 114 then 0x800017bde3a0e4853a158da1c8966463595 else 0)) else (if j < 116 then (if j = 115 then 0x80001951d2b71da4bdfb962258368a50da5 else 0) else (if j < 117 then (if j = 116 then 0x8000195601b41fe3bdf29922a80e9352192 else 0) else (if j = 117 then 0x80001809d9a9da65e6608f229806685bdbe else 0))))) else (if j < 123 then (if j < 120 then (if j < 119 then (if j = 118 then 0x80001849dc9d9c75b66790a287e65c61db5 else 0) else (if j = 119 then 0x8000185a1cacdf74a1ff932308368357197 else 0)) else (if j < 121 then (if j = 120 then 0x8000199e20b4a084519398e2f856964d58e else 0) else (if j < 122 then (if j = 121 then 0x800018198e9a21e69e3e8b21588e45679b4 else 0) else (if j = 122 then 0x800018119f88e156e66b8aa1984e2f6f9b8 else 0)))) else (if j < 126 then (if j < 124 then (if j = 123 then 0x800018c1829c1d96ae5c8f21a82e48635c5 else 0) else (if j < 125 then (if j = 124 then 0x800017f5ed9d1fa656148d22786256615ae else 0) else (if j = 125 then 0x80001911d0991ed61e1793225822565f9b1 else 0))) else (if j < 127 then (if j = 126 then 0x800018e5d399e41579f09221d8765c61d99 else 0) else (if j < 132 then (if j = 127 then 0x80001816119961957e0d8fa2b8465d62d9d else 0) else (if j = 132 then 0x803ffcb64d4b22163daa471e88aa84b8972 else 0)))))) else (if j < 201 then (if j < 186 then (if j < 151 then (if j < 143 then (if j = 142 then 0x800019814d6c6ba6823aa1d5a442c68a21e else 0) else (if j = 143 then 0x8000197942616a872e5ea2d5f416d384e29 else 0)) else (if j < 172 then (if j = 151 then 0x80001a3d0464ea072e65a555c3eac587e30 else 0) else (if j < 184 then (if j = 172 then 0x80398ffe551da862a2034f5ffa21dcba97d else 0) else (if j = 184 then 0x803ffdaa155a25460d42435f088e76ba987 else 0)))) else (if j < 197 then (if j < 187 then (if j = 186 then 0x803ffc3e7b52a6051188491e989e65c3962 else 0) else (if j < 196 then (if j = 187 then 0x803ffcfe0c5b2315f59d41a0e8be2fcd15e else 0) else (if j = 196 then 0x800018f57f70e9975e039e5684a2b28d212 else 0))) else (if j < 199 then (if j = 197 then 0x800018317275afd6c5ed9e15e472cd90602 else 0) else (if j < 200 then (if j = 199 then 0x800018218469ed37ddf39e56446ed28ca07 else 0) else (if j = 200 then 0x8000190932692f171625a215a3f6e08ae16 else 0))))) else (if j < 232 then (if j < 205 then (if j < 204 then (if j = 201 then 0x80001941855c2977de23a1d5d472c887a1a else 0) else (if j = 204 then 0x800019a52c56a8d85e67a35683fece82e31 else 0)) else (if j < 229 then (if j = 205 then 0x800019d95c63e8179a2ea2d5f45eb789623 else 0) else (if j < 231 then (if j = 229 then 0x8034568df84075184a00889bd3e3ff3fe29 else 0) else (if j = 231 then 0x8034e5da0c3af718e1e98bdba3f3ff3ba2b else 0)))) else (if j < 319 then (if j < 259 then (if j = 232 then 0x8035063a0446b62869d7899c73c7ff3ae34 else 0) else (if j < 265 then (if j = 259 then 0x80001cf0f363643576999cd665fa816ba7a else 0) else (if j = 265 then 0x8037032a0b5f39e7da1a8d5c53c7ff37a36 else 0))) else (if j < 324 then (if j = 319 then 0x8005344eb874c80ffde84cdee82170d321d else 0) else (if j < 325 then (if j = 324 then 0x8000137e7a800b7e8a4f4c1ec80967d6a25 else 0) else (if j = 325 then 0x8000159a8c6e4c2c3e864f1f67ad87cd62a else 0))))))) else (if j < 514 then (if j < 416 then (if j < 356 then (if j < 353 then (if j < 330 then (if j = 328 then 0x800014fe7a7e082dfe504cdee7f17ad2a23 else 0) else (if j = 330 then 0x8009b3c2838249cffde9529e68516ecf215 else 0)) else (if j < 354 then (if j = 353 then 0x800b06aab58ee04d700185e20851c36aa3b else 0) else (if j < 355 then (if j = 354 then 0x800b169eba8ddf9da4018621f83dca69e3d else 0) else (if j = 355 then 0x8003e776a796212c30018de1b881ca5c648 else 0)))) else (if j < 373 then (if j < 357 then (if j = 356 then 0x8000b81ab39561db3c0191219891b85be4b else 0) else (if j < 358 then (if j = 357 then 0x800018be94991d0904c7962138a9cf53647 else 0) else (if j = 358 then 0x80001722d38d1f6c1c2f8e62b87db659a53 else 0))) else (if j < 375 then (if j = 373 then 0x8000198a52995c66498f9a1f68cddb5523e else 0) else (if j < 385 then (if j = 375 then 0x800019b676941d660d749b9fc89dd955a3d else 0) else (if j = 385 then 0x80001b068d5fdda669aaaee6f5522d67db2 else 0))))) else (if j < 449 then (if j < 418 then (if j < 417 then (if j = 416 then 0x8000152e69730fbb7ea9531f478d8dc8a32 else 0) else (if j = 417 then 0x80001452897788bdce894c1f07a97ad5a2b else 0)) else (if j < 419 then (if j = 418 then 0x800093aaaf71444ffe5f41de784530eae29 else 0) else (if j < 442 then (if j = 419 then 0x800013c2698007bef67048de38055cdea29 else 0) else (if j = 442 then 0x80001906689c55a77dae986058c1e051e42 else 0)))) else (if j < 454 then (if j < 450 then (if j = 449 then 0x80001aa24898d702de87a39cb8d1fb52235 else 0) else (if j < 451 then (if j = 450 then 0x800019965d94184685ca9c1f9895e553a3f else 0) else (if j = 451 then 0x800019ca3d9a16c5063c9d5e08d1f053e3b else 0))) else (if j < 455 then (if j = 454 then 0x80001a326c9854b3ee63a09e58a9f551639 else 0) else (if j < 513 then (if j = 455 then 0x80001a4254998fe3b6cba39c98b20850a39 else 0) else (if j = 513 then 0x800016726b4fb6f5e5cd9064029bd520a7f else 0)))))) else (if j < 637 then (if j < 592 then (if j < 519 then (if j < 515 then (if j = 514 then 0x80001732515af0148e4c8fe4530fa527279 else 0) else (if j = 515 then 0x800016d65a5236f565d98f23b29bdb2327c else 0)) else (if j < 574 then (if j = 519 then 0x800017be3c582fd46a558fa3e3379d29a77 else 0) else (if j < 589 then (if j = 574 then 0x803ff85f91750af66a36adcdb47bae44a91 else 0) else (if j = 589 then 0x800016b2565ff21569fc916412efad26279 else 0)))) else (if j < 596 then (if j < 593 then (if j = 592 then 0x800015ba7260ba86595b8e63c2afbb27282 else 0) else (if j < 595 then (if j = 593 then 0x800884329d75315d98018621b3a76a42264 else 0) else (if j = 595 then 0x800017222f59f5a581e191a372efb82567a else 0))) else (if j < 598 then (if j = 596 then 0x80001682596039a581868f638293d125a7c else 0) else (if j < 636 then (if j = 598 then 0x800016d63e4cf455064c8ea3e2d7c622287 else 0) else (if j = 636 then 0x800018824a9967c4bd857f6308fe946a558 else 0))))) else (if j < 645 then (if j < 642 then (if j < 638 then (if j = 637 then 0x8000190a2fa3a4a4dd8180627932926855a else 0) else (if j = 638 then 0x8000189e8b8e29b56125786448c6886f16a else 0)) else (if j < 643 then (if j = 642 then 0x800018ca019ce3d51dd485a228f6916695e else 0) else (if j < 644 then (if j = 643 then 0x800018dde0a222459dd584e1b9268d64168 else 0) else (if j = 644 then 0x80001949dea6a04505f188a189128e6495e else 0)))) else (if j < 705 then (if j < 697 then (if j = 645 then 0x8000191e4f952604fd7a7fe348ea836d15e else 0) else (if j < 703 then (if j = 697 then 0x803bd0e3ff2c58a8eb4f6ea936c9884137e else 0) else (if j = 703 then 0x803ff0e253a614a8478267e605d99e44fd8 else 0))) else (if j < 707 then (if j = 705 then 0x803ff43a337c14777faa64a585f9a143be6 else 0) else (if j < 708 then (if j = 707 then 0x8000182e38a3662471b17fe2b93a9269951 else 0) else (if j = 708 then 0x800018e1f5aa5f1541ec83a1b95a7b68161 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 27 oHint uHint (27+k)) 752 4 := by
  decide +kernel


theorem checked : Rows 27 28 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row027

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
