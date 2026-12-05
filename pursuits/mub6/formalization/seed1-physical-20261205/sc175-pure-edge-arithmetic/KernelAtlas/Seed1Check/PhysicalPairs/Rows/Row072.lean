import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row072

private def oHint (j : Nat) : Nat := (if j < 490 then (if j < 209 then (if j < 101 then (if j < 98 then (if j < 93 then (if j = 90 then 0x3f50d5b615ffc4f27b7dd5db728ea90cf7e else 0) else (if j = 93 then 0x3e1165b21cffc2d24ba7d05a5262b811f8d else 0)) else (if j < 99 then (if j = 98 then 0x4410761e2afc00136376d05b52d6b90e76f else 0) else (if j = 99 then 0x4ccd15da36ffc5121371bd5df4227b0f378 else 0))) else (if j < 103 then (if j < 102 then (if j = 101 then 0x494ea65a34ffc1724b7fbedc8342a413f85 else 0) else (if j = 102 then 0x518cc53e61ffc2927b79b25e24ea620db8d else 0)) else (if j < 207 then (if j = 103 then 0x570c462e56ffc2e28343addff4a66c0fb82 else 0) else (if j < 208 then (if j = 207 then 0x729085aee39286a93eb393eff006465e2f1 else 0) else (if j = 208 then 0x7190d602dd8d88b8f2ad8fb060063862af8 else 0))))) else (if j < 214 then (if j < 211 then (if j < 210 then (if j = 209 then 0x7710152ef59a44b92ac69970a0065458ed7 else 0) else (if j = 210 then 0x76d0057af2934738bec592f19006455cae2 else 0)) else (if j < 212 then (if j = 211 then 0x798ec55adb9147693ecb91b1a00652552f6 else 0) else (if j < 213 then (if j = 212 then 0x7b0ee55ae68f4918b2d18a7350063f5a6f7 else 0) else (if j = 213 then 0x7f8ec50af7988538bae79672b0066052ecd else 0)))) else (if j < 487 then (if j < 292 then (if j = 214 then 0x830dd59ae4900508ab028833f0065c51efb else 0) else (if j = 292 then 0x8fc953cef79a069942fb88f8e006743330a else 0)) else (if j < 488 then (if j = 487 then 0xbbe1187175ffe67518d7439d278b6b5567b else 0) else (if j < 489 then (if j = 488 then 0xbb60f86184ffe60528cf431c07ab745aa69 else 0) else (if j = 489 then 0xbca2585169ffe5f558e2415d57537454e87 else 0)))))) else (if j < 500 then (if j < 495 then (if j < 492 then (if j < 491 then (if j = 490 then 0xbe2278414cffe9a598b9435c97838051a83 else 0) else (if j = 491 then 0xbba267a171ffe78590de439c07877f56a74 else 0)) else (if j < 493 then (if j = 492 then 0xbca2a8016dffe5151112405c676b835b26e else 0) else (if j < 494 then (if j = 493 then 0xbfe3684548ffe85544e63e9c676b9054e80 else 0) else (if j = 494 then 0xbee327d546ffe7b53512409cc76b8b54679 else 0)))) else (if j < 497 then (if j < 496 then (if j = 495 then 0xbe2267c54fffe96554ea42dbd7b38954e6c else 0) else (if j = 496 then 0xc0e2586141ffe884e4fd3fdc979b8b54673 else 0)) else (if j < 498 then (if j = 497 then 0xbe2267c553ffe8556cf1429ae7b7955aa5a else 0) else (if j < 499 then (if j = 498 then 0xbea4979d26ffea05ccf3425ca73f914fa8d else 0) else (if j = 499 then 0xc16428090fffea757500409d2743954e28c else 0))))) else (if j < 682 then (if j < 502 then (if j < 501 then (if j = 500 then 0xbee4072531ffea55b10942db778f9e5326e else 0) else (if j = 501 then 0xc0e4279518ffec15c4e5419b778fa350e78 else 0)) else (if j < 510 then (if j = 502 then 0xc1a417d50effe98565223fdbd777a655e68 else 0) else (if j < 675 then (if j = 510 then 0xc4a503ca8e2efdbb4d1e422d7007afbc182 else 0) else (if j = 675 then 0x85f1e6061d8975b8d4a3ffe2820f67470d2 else 0)))) else (if j < 687 then (if j < 686 then (if j = 682 then 0x85f21751bf8f767804c0ffe302b348468c0 else 0) else (if j = 686 then 0x863349614b96b676dcdfffe2a32735478b6 else 0)) else (if j < 717 then (if j = 687 then 0x84f218b9738f372730e0ffe3034b2a47cb1 else 0) else (if j < 723 then (if j = 717 then 0x82331bb8ac9af5d5f120ffe0b3772f4a0be else 0) else (if j = 723 then 0x7df24ee41f8c35e5015dffde93a72c4d0cb else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 514 then (if j < 260 then (if j < 243 then (if j < 150 then (if j < 145 then (if j < 140 then (if j = 136 then 0x8036b519905420dffdd271970661fbdcdc8 else 0) else (if j < 144 then (if j = 140 then 0x80343cda358417960d8bffddb4ba3859957 else 0) else (if j = 144 then 0x8033cd19f98155f5c1f3ffde5486405c149 else 0))) else (if j < 146 then (if j = 145 then 0x8033cd4dda7dd844ca31ffde4496365ed45 else 0) else (if j < 149 then (if j = 146 then 0x8033ad0e1187566565d3ffddb4a23f5cd49 else 0) else (if j = 149 then 0x80345d09fd8817353de6ffddf4823e5c950 else 0)))) else (if j < 167 then (if j < 165 then (if j = 150 then 0x80349da9d68415d4ce2affde44c62e5ed41 else 0) else (if j < 166 then (if j = 165 then 0x80001960a778e378f6b08ce4125ad08361a else 0) else (if j = 166 then 0x8000175d5067e5696a918263a2facc87617 else 0))) else (if j < 191 then (if j < 168 then (if j = 167 then 0x8000157d877725ea5a548123333eca8e5fb else 0) else (if j = 168 then 0x800014121a5d27ba7e5b78a2d3b6ca915f7 else 0)) else (if j < 242 then (if j = 191 then 0x8037d55d4f5f632ffdb07416c635f0e2dc0 else 0) else (if j = 242 then 0x80001b784d79a2d7b2da926491fed87c626 else 0))))) else (if j < 252 then (if j < 246 then (if j < 244 then (if j = 243 then 0x800017a9517863992e6785e3d336be86a0a else 0) else (if j < 245 then (if j = 244 then 0x8000175d247ae5292a868663b2f2cf8520f else 0) else (if j = 245 then 0x800019f0f26922f862ad88e432bac781a1f else 0))) else (if j < 248 then (if j < 247 then (if j = 246 then 0x80001621fa5366a9866c7b6353a6c18ae09 else 0) else (if j = 247 then 0x80001669996b26b97a5f7f638362ce88606 else 0)) else (if j < 250 then (if j = 248 then 0x80001459fa6fa6ca563a7be303d2c78f5eb else 0) else (if j = 250 then 0x80001695a85fa6a9ee577d23735ec88ca06 else 0)))) else (if j < 255 then (if j < 253 then (if j = 252 then 0x800018e4a5786649668b87a4228ed585614 else 0) else (if j < 254 then (if j = 253 then 0x800a4dfc0168a2b74ae1956392faac78625 else 0) else (if j = 254 then 0x80001adc277325c8d2cb8d2451fee480623 else 0))) else (if j < 258 then (if j < 256 then (if j = 255 then 0x80001980c267a6a9368e85a4229ed685218 else 0) else (if j = 256 then 0x8000cd78016aa21753049524b1ceda7a22b else 0)) else (if j < 259 then (if j = 258 then 0x80001b983f616628a6cf8ae4521ae57fe26 else 0) else (if j = 259 then 0x80001a34ec68e4c7c6ac7d65033ab181636 else 0)))))) else (if j < 323 then (if j < 309 then (if j < 263 then (if j < 261 then (if j = 260 then 0x8008bf64015da2466ef1966392d6bd75e22 else 0) else (if j < 262 then (if j = 261 then 0x800018cd7b556588c67b81a3d33ec385617 else 0) else (if j = 262 then 0x80001635fd4fa889964f6ce3e45aad8ee11 else 0))) else (if j < 277 then (if j = 263 then 0x80001d38644d655796e08b64b242d67ca2e else 0) else (if j < 280 then (if j = 277 then 0x800017527787443e65b8aea36589f28e17d else 0) else (if j = 280 then 0x800016665192899db9c0ace375c2058817b else 0)))) else (if j < 312 then (if j < 310 then (if j = 309 then 0x8000162a7682090e6dc9b023f559ff89d7e else 0) else (if j < 311 then (if j = 310 then 0x8000174a617d916c55a9aa2445f9e78858b else 0) else (if j = 311 then 0x800018c2767d094e653d966566bda69619e else 0))) else (if j < 321 then (if j < 320 then (if j = 312 then 0x8000170e388bd42bf196a4a3c671e687d8d else 0) else (if j = 320 then 0x803da3e2529113bffd2cd794759b2944db4 else 0)) else (if j < 322 then (if j = 321 then 0x803ff501f29cd8ad915cdb1535bf2e405a0 else 0) else (if j = 322 then 0x803ff3f5eea655deb161dd54958f3643597 else 0))))) else (if j < 417 then (if j < 327 then (if j < 325 then (if j = 323 then 0x803d253a32a1d19ffcd2d59605433a435ae else 0) else (if j < 326 then (if j = 325 then 0x803ff472629a8eff9136d793a58b5a4359b else 0) else (if j = 326 then 0x803ff551eba8558c25aed6d4e5e33f46d82 else 0))) else (if j < 397 then (if j < 331 then (if j = 327 then 0x803ff3f1d2b2d43e2989d91505af444697f else 0) else (if j = 331 then 0x803ff58a00afd12d9954d3d595a35d43d80 else 0)) else (if j < 416 then (if j = 397 then 0x803ff35dfd89da8a12d5f0dab72a527ec79 else 0) else (if j = 416 then 0x803ff3d615a6548cddced25436574348976 else 0)))) else (if j < 506 then (if j < 419 then (if j = 417 then 0x803ff38249a74daf2987d69345ab5b48d85 else 0) else (if j < 421 then (if j = 419 then 0x803f933214b210cffd3dd1d545df4c45586 else 0) else (if j = 421 then 0x803ff4e230b4484c761cb31617a31c51187 else 0))) else (if j < 512 then (if j < 511 then (if j = 506 then 0x80001691da55de0a3abba658d465f69966d else 0) else (if j = 511 then 0x803ff7079e62a60216389c3cc03e4551233 else 0)) else (if j < 513 then (if j = 512 then 0x803ff4f7e360f145a8e6a87d40723b4d607 else 0) else (if j = 513 then 0x803ff8af565d94207bad8fbbb0224f53666 else 0))))))) else (if j < 689 then (if j < 631 then (if j < 536 then (if j < 517 then (if j < 515 then (if j = 514 then 0x803b1903206c4e4043ff85b6414a425ee78 else 0) else (if j < 516 then (if j = 515 then 0x803a98ff185d9e80074f8af5b1aa385f260 else 0) else (if j = 516 then 0x803ff78b7a4bab217a6d9bbba076425123d else 0))) else (if j < 518 then (if j = 517 then 0x803f68735556e94006a797fae02e465425a else 0) else (if j < 519 then (if j = 518 then 0x803ff71b9a653050c9dd9fbba03e3c54234 else 0) else (if j = 519 then 0x803939630861d5d007bf82b371ee3a63a7f else 0)))) else (if j < 596 then (if j < 544 then (if j = 536 then 0x803ff1c3aeb39e4639a138a99a6e1d52681 else 0) else (if j < 589 then (if j = 544 then 0x803ff023c28fa7d88d575627f91a5f43670 else 0) else (if j = 589 then 0x803d27c32d7b833317ff91fa401a5655264 else 0))) else (if j < 598 then (if j < 597 then (if j = 596 then 0x803bc84f366c9cb0073f8ff800de3f5be5f else 0) else (if j = 597 then 0x803f27af585f655006f196bac04a3d5665a else 0)) else (if j < 630 then (if j = 598 then 0x803d392f0f5b534027ff877770c64a5b686 else 0) else (if j = 630 then 0x80001956803ba1041f25b86702067750278 else 0))))) else (if j < 643 then (if j < 634 then (if j < 632 then (if j = 631 then 0x80001a2286262404fedbbbe702327a4b26e else 0) else (if j < 633 then (if j = 632 then 0x800017a2654fda66eb0fb625325e675b26e else 0) else (if j = 633 then 0x80001ad65b4f9e862a42df20d3765954dee else 0))) else (if j < 641 then (if j < 635 then (if j = 634 then 0x80001c6a66475cf5324cf060e3065250ddc else 0) else (if j = 635 then 0x80001c7a3946df453651eca0230262509e8 else 0)) else (if j < 642 then (if j = 641 then 0x803ff91566882fba54b07165383ea43ea38 else 0) else (if j = 642 then 0x803ff9ad577fec89d5106ce557d6b342646 else 0)))) else (if j < 660 then (if j < 644 then (if j = 643 then 0x803ff9a10198681af9056c65d7eea040658 else 0) else (if j < 645 then (if j = 644 then 0x803ff9e4f890e5ca895e6a65d752b642e66 else 0) else (if j = 645 then 0x803ff9b5be637439b4a6652337cad046a59 else 0))) else (if j < 668 then (if j < 661 then (if j = 660 then 0x80378671ff483ff8ed08b694b32bd16dd89 else 0) else (if j = 661 then 0x803a0655d64fffe93d06c1945263ff6cd6c else 0)) else (if j < 688 then (if j = 668 then 0x803775e9f559fff914e1b954431fd56dd84 else 0) else (if j = 688 then 0x80001e2a22461ed43a46f92072a2654d9d1 else 0)))))) else (if j < 703 then (if j < 696 then (if j < 693 then (if j < 691 then (if j = 689 then 0x80001c824c49dd05963ceea0e31a5a501d8 else 0) else (if j < 692 then (if j = 691 then 0x80001bda614edbe54660ebe0f30e5351de6 else 0) else (if j = 692 then 0x80001bf64a4e1a85fe5aebe0e3365a501dd else 0))) else (if j < 694 then (if j = 693 then 0x80001dba10425e053251f4e052e2674cdd6 else 0) else (if j < 695 then (if j = 694 then 0x80001e9df046dfc40258f7e02282734cdd7 else 0) else (if j = 695 then 0x80001d3a114c5e74da55f1e082b2734e1d9 else 0)))) else (if j < 699 then (if j < 697 then (if j = 696 then 0x80001cd62b4f5d84ae63ef6082ca634fde7 else 0) else (if j < 698 then (if j = 697 then 0x80001d4232409b858667eca0c37a444ede5 else 0) else (if j = 698 then 0x80005fb5da37ddb46a6cffdfe2b66348dce else 0))) else (if j < 701 then (if j < 700 then (if j = 699 then 0x80001e51cc46de14ce74f39fd2c66e4c5e5 else 0) else (if j = 700 then 0x80015ffdb3389f441e76fe20128e75491c9 else 0)) else (if j < 702 then (if j = 701 then 0x8004cffd724a6093d66cec5f831e6e515da else 0) else (if j = 702 then 0x80001e75e84bdcf3fe80f7e07276704b9df else 0))))) else (if j < 745 then (if j < 706 then (if j < 704 then (if j = 703 then 0x80001d95bc4fde151e79eea012ca784dde4 else 0) else (if j < 705 then (if j = 704 then 0x80015ffda34120136a82fca022468349dce else 0) else (if j = 705 then 0x80035ffd7c415d946691f3e002f66c4bdd7 else 0))) else (if j < 708 then (if j < 707 then (if j = 706 then 0x800c4ffd444c20d41e7bd95fb4165d591d7 else 0) else (if j = 707 then 0x803ff845a28c706934d369a41812a945e53 else 0)) else (if j < 709 then (if j = 708 then 0x803ff8fd09a2a1faf95e65e5a7ce9543a7c else 0) else (if j = 709 then 0x803ff87d2f9da839e9487026384a8d3fe40 else 0)))) else (if j < 748 then (if j < 746 then (if j = 745 then 0x8005bffd384bdf842e98ea1fd30e7a501dd else 0) else (if j < 747 then (if j = 746 then 0x8005effd184fa113e2a1e6df82de8b515e3 else 0) else (if j = 747 then 0x800f2ffd124ea064c680cc1f9496585d5e3 else 0))) else (if j < 750 then (if j < 749 then (if j = 748 then 0x800f6ffd124ba244468cce9fa45a655cddb else 0) else (if j = 749 then 0x800f4ffd0b4ae2048a88c9df44426f5e1eb else 0)) else (if j < 751 then (if j = 750 then 0x800ffffd193a23b4f288c89f14367a5e1ec else 0) else (if j = 751 then 0x80122ffd56362374d667bf5f34da5f625ed else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 72 oHint uHint (72+k)) 704 7 := by
  decide +kernel


theorem checked : Rows 72 73 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row072

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
