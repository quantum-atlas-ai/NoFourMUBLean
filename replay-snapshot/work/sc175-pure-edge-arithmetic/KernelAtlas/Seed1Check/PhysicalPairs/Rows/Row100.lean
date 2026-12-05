import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row100

private def oHint (j : Nat) : Nat := (if j < 397 then (if j < 390 then (if j < 382 then (if j < 380 then (if j = 379 then 0x464fe3e1a9ffe572ae532c78377f1b321e8 else 0) else (if j < 381 then (if j = 380 then 0x449043e9d0ffe592ae292d3797372a381da else 0) else (if j = 381 then 0x494ed429e5ffe7b126412a3a870efd3bdde else 0))) else (if j < 383 then (if j = 382 then 0x4d0c8375e8ffe2c246742bfcb72ee22f1fa else 0) else (if j < 389 then (if j = 383 then 0x488eb3da07ffe5d1e2262db986e7123c9d5 else 0) else (if j = 389 then 0x425263959bffe3e3f2413333b7db5a2e5ce else 0)))) else (if j < 393 then (if j < 391 then (if j = 390 then 0x4390c36db6ffe3b3fe3134b4879f5f309bd else 0) else (if j < 392 then (if j = 391 then 0x43d10395deffe7125a302f76376b43369c8 else 0) else (if j = 392 then 0x4312030db6ffe6138a4136f2c7f7762f9a8 else 0))) else (if j < 395 then (if j < 394 then (if j = 393 then 0x4291c3d1beffe852be1532f377ab773899b else 0) else (if j = 394 then 0x478e63a598ffe4733e612e7867b32c2c9d4 else 0)) else (if j < 396 then (if j = 395 then 0x48cf3379abffe6326a722fb7d7c72c2d9ce else 0) else (if j = 396 then 0x474ed2fdd6ffe1c3ae5d31f7e7832b2ade3 else 0))))) else (if j < 642 then (if j < 638 then (if j < 636 then (if j = 397 then 0x3f4df38e10ffe712460427b8e7137131db6 else 0) else (if j < 637 then (if j = 636 then 0x4c6e2d36c66281b9a2016ab210061a77319 else 0) else (if j = 637 then 0x4b2afc46ba74c0193e32656f50de2973328 else 0))) else (if j < 640 then (if j < 639 then (if j = 638 then 0x5bf0de1acd4dc86ae9577f701005e788ed0 else 0) else (if j = 639 then 0x512fbd9eea4dc6fa0da56ff22006047b705 else 0)) else (if j < 641 then (if j = 640 then 0x4c2c9cf6e767c01a31d36aef50721d76328 else 0) else (if j = 641 then 0x456a9bf6c871c018ce5a5e3060be346d34a else 0)))) else (if j < 645 then (if j < 643 then (if j = 642 then 0x492a1bbabc75c018c26b61af4122336e732 else 0) else (if j < 644 then (if j = 643 then 0x4867cb0ab97f80186e855ded41ae3b6c342 else 0) else (if j = 644 then 0x4b673ad2b48340184a935fec521a396cf2e else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0x516f2d6ad65c821a31d47370c006107af04 else 0) else (if j = 707 then 0x4baa6c1e91754019166865afd0d2307770c else 0)) else (if j < 709 then (if j = 708 then 0x4e255a5e9d86c01866ae616b12723e71b13 else 0) else (if j = 709 then 0x49275ad28f80801856ba5eadc19e3e70f28 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 204 then (if j < 144 then (if j < 122 then (if j < 117 then (if j < 113 then (if j = 112 then 0x803ff363392e2748629356f5b1a633ac9da else 0) else (if j < 114 then (if j = 113 then 0x803ff29b111ca699cee459b5520e33aa1c5 else 0) else (if j = 114 then 0x803ff20b38242f196a535c73f1de23adddd else 0))) else (if j < 119 then (if j < 118 then (if j = 117 then 0x803ff37756389f18f6a95576218e47a89dd else 0) else (if j = 118 then 0x803ff4bf601920882ae752b6120a46a65d5 else 0)) else (if j < 121 then (if j = 119 then 0x803ff383913424c7e26956f4d1ae3ba75f4 else 0) else (if j = 121 then 0x803ff2e6cd1eec8b564959b4d1be30b09cb else 0)))) else (if j < 139 then (if j < 125 then (if j < 124 then (if j = 122 then 0x803ed412ec006afa6eae5973f27e2faa5c4 else 0) else (if j = 124 then 0x803ff2bb4726a9aa6a2859f411c235abde3 else 0)) else (if j < 127 then (if j = 125 then 0x803ff5974d09a459767150b5a1ea49aa9d9 else 0) else (if j = 127 then 0x803ff397731529e8e6695933c21e34a89e3 else 0))) else (if j < 142 then (if j < 140 then (if j = 139 then 0x800017ea37889c690da189a4f6ae2d825a9 else 0) else (if j = 140 then 0x8000187a648ddad8c5668c2566be12815b3 else 0)) else (if j < 143 then (if j = 142 then 0x80001722559a5587ca288fa7aa31106d202 else 0) else (if j = 143 then 0x800016423d8e95a90a5b8f27ea7cf76aa0d else 0))))) else (if j < 163 then (if j < 151 then (if j < 146 then (if j = 144 then 0x800018c2508798183dd08d66570e11751be else 0) else (if j < 148 then (if j = 146 then 0x80001852519619b7d1b38d2647220c795ac else 0) else (if j = 148 then 0x8000180632915e07d1b28ce5a6e21b8119a else 0))) else (if j < 158 then (if j < 157 then (if j = 151 then 0x80001782219395c8623a91a71a451469e03 else 0) else (if j = 157 then 0x80001656384920e84af261e674e23cb61c7 else 0)) else (if j < 162 then (if j = 158 then 0x800015523b5ae328e69f636674ae49b21d0 else 0) else (if j = 162 then 0x800015aa545a21c832b66326b4ba3db2dd3 else 0)))) else (if j < 197 then (if j < 168 then (if j < 165 then (if j = 163 then 0x800015ea1c5aa2c806d864e5e4ca3db25d6 else 0) else (if j = 165 then 0x800019d27f3c9d67be5077a794a20ba2de6 else 0)) else (if j < 196 then (if j = 168 then 0x80001982d6215f2792677d66d4120ba85e9 else 0) else (if j = 196 then 0x8000168a829e9178fe028ea80a9cfd6e1f5 else 0))) else (if j < 200 then (if j < 199 then (if j = 197 then 0x8000159a4da218f8a2058d279a80f373200 else 0) else (if j = 199 then 0x800014e64f9496ea42258d682ad8da70202 else 0)) else (if j < 201 then (if j = 200 then 0x800015f211955ab9162d8e672a70f76fa0c else 0) else (if j = 201 then 0x800016ae7a851299be2c9068da64fb6a9fb else 0)))))) else (if j < 523 then (if j < 247 then (if j < 222 then (if j < 205 then (if j = 204 then 0x800015f22582d4ea9e638fe7cac8e86860d else 0) else (if j < 221 then (if j = 205 then 0x8000178a708fd188ea1691a81a4d12695f6 else 0) else (if j = 221 then 0x800019baad5a20883564859f44922fc458e else 0))) else (if j < 243 then (if j < 227 then (if j = 222 then 0x80001a1ebf49e3289538839f746e39c8582 else 0) else (if j = 227 then 0x80001be6c75f17e865288a1ee45636c5186 else 0)) else (if j < 244 then (if j = 243 then 0x800019f6b53e9e570e2679e7248e00a3df0 else 0) else (if j = 244 then 0x8000196a9a44a046da3a796734aa0da15e8 else 0)))) else (if j < 264 then (if j < 254 then (if j < 249 then (if j = 247 then 0x80001abea730224636307be7248204a51e4 else 0) else (if j = 249 then 0x80001a62f82a1de66e477ea76409f7a61fb else 0)) else (if j < 259 then (if j = 254 then 0x80001b421d32a18746587767d4d60fa39d0 else 0) else (if j = 259 then 0x80001bf6683221457e5778686492099e9ee else 0))) else (if j < 520 then (if j < 292 then (if j = 264 then 0x80001c126c34a004da7e7728e432129e5fa else 0) else (if j = 292 then 0x803ffc31988aa269fc8f3667688e0c5f702 else 0)) else (if j < 522 then (if j = 520 then 0x8031f3c7ff82d9f9551f93b048b59671537 else 0) else (if j = 522 then 0x80338487ff831c48f4e194f178f17d71527 else 0))))) else (if j < 550 then (if j < 526 then (if j < 524 then (if j = 523 then 0x803453bbff7f1c78fd209632d8fd7d70d0d else 0) else (if j < 525 then (if j = 524 then 0x8034c3abff8e9d985cfa95f2b8d1757191e else 0) else (if j = 525 then 0x8033a3c3ff8599d8f5319631b8f58b70d11 else 0))) else (if j < 547 then (if j < 544 then (if j = 526 then 0x8036e47fff88de8814e197b3f91d64744f6 else 0) else (if j = 544 then 0x803ffbcd599695974a2c446228b6ea8d57a else 0)) else (if j < 549 then (if j = 547 then 0x803ffe29c98acd44fa6f452398d6e49314b else 0) else (if j = 549 then 0x803ffcddb598cf96023749e3d84ae79bd31 else 0)))) else (if j < 592 then (if j < 587 then (if j < 568 then (if j = 550 then 0x803ffd09a98e09a6e688476388770091147 else 0) else (if j = 568 then 0x800015e3179cd8f8954558dcb895c18d6b0 else 0)) else (if j < 588 then (if j = 587 then 0x800836924176df0ffc4f99a336d66887933 else 0) else (if j = 588 then 0x8000173e3d56acae24459ea3461ab78f4de else 0))) else (if j < 601 then (if j < 600 then (if j = 592 then 0x80001849b96a662a5d8f972155d6c98f915 else 0) else (if j = 600 then 0x80361397ff921dc7e90c97f409056970105 else 0)) else (if j < 605 then (if j = 601 then 0x80383487ff842087b4e99876898545710da else 0) else (if j = 605 then 0x803983c3ff9321f6b106983809553f718d1 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 100 oHint uHint (100+k)) 672 11 := by
  decide +kernel


theorem checked : Rows 100 101 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row100

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
