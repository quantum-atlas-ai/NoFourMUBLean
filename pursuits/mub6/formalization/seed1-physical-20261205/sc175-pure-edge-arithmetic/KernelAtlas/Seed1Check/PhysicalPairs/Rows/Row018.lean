import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row018

private def oHint (j : Nat) : Nat := (if j < 423 then (if j < 234 then (if j < 229 then (if j < 54 then (if j < 52 then (if j = 51 then 0xb371110f6db00aac39bb2eb26007ec8321e else 0) else (if j = 52 then 0xb9f0009f3dbac8bd55b532719017ff879f5 else 0)) else (if j < 56 then (if j = 54 then 0xb86ee1a75cba886c2da533f2d007d2925dd else 0) else (if j = 56 then 0xb1f0823386b14acac5b12ab4a007d387211 else 0))) else (if j < 231 then (if j < 230 then (if j = 229 then 0x30de74b6288a3ff3dd8f1c1dfd3a213cf45 else 0) else (if j = 230 then 0x2c6113ca368d7ff3fda71f602c2e0736b8b else 0)) else (if j < 232 then (if j = 231 then 0x311eb416308f7ff439821e1facb61e37f5a else 0) else (if j < 233 then (if j = 232 then 0x2c9ee402648efff3997f161e0cc62e3bb6f else 0) else (if j = 233 then 0x2ba013ca298f7ff3c5b921dd9cb2073ab7b else 0))))) else (if j < 238 then (if j < 236 then (if j < 235 then (if j = 234 then 0x325d3379fb9a3ff459aa271d8d420f37747 else 0) else (if j = 235 then 0x2c5ef3a642963ff3a9961d5b7d2e223d368 else 0)) else (if j < 237 then (if j = 236 then 0x305db28dfaa27ff465c22d9bdd36023775a else 0) else (if j = 237 then 0x33dc03be0d9cfff4158c235acdf22a3cb27 else 0))) else (if j < 240 then (if j < 239 then (if j = 238 then 0x111b0331f699bff1ba6e041c5fce061ebb3 else 0) else (if j = 239 then 0x2b61026626963ff43ddc2a1fcbb9ec347ab else 0)) else (if j < 241 then (if j = 240 then 0x2ae1526a4696bff439b923a09b99fc333b1 else 0) else (if j < 265 then (if j = 241 then 0x1a2031ba167d7e33f6a716e1ac81d1263ff else 0) else (if j = 265 then 0x259f81162f9c7ff499f61ddf5c9dfb2f7ae else 0)))))) else (if j < 432 then (if j < 427 then (if j < 425 then (if j < 424 then (if j = 423 then 0x43650822bd005f4ab2a95db4b848a15ff00 else 0) else (if j = 424 then 0x46643856b1005fbaee8f64723844a564af7 else 0)) else (if j < 426 then (if j = 425 then 0x45a56816a400600aa2be5c35684cb45fae9 else 0) else (if j = 426 then 0x3b63289674005c3bc6c25bf4f80c8263b24 else 0))) else (if j < 429 then (if j < 428 then (if j = 427 then 0x376368a264005b3c0ace59f678046c60b37 else 0) else (if j = 428 then 0x3be1890e73005b0c0ea164f258187066b2d else 0)) else (if j < 430 then (if j = 429 then 0x41e3988676005e4b6aba5eb3c820a264b03 else 0) else (if j < 431 then (if j = 430 then 0x3da3b8aa62005d4bbac25cb558148862b16 else 0) else (if j = 431 then 0x35e1193e360059eceeaf643387c84d69b48 else 0))))) else (if j < 436 then (if j < 434 then (if j < 433 then (if j = 432 then 0x3361c8fa1b0059ac8efa55b757bc696573f else 0) else (if j = 433 then 0x3d9f19ae29005a3c7ab667b177e0776e31a else 0)) else (if j < 435 then (if j = 434 then 0x365fb99a050058acc6e75f3517cc6167f36 else 0) else (if j = 435 then 0x331ef9e5cf00588d56ea607527844c6cf43 else 0))) else (if j < 438 then (if j < 437 then (if j = 436 then 0x2b9e79ba0200547df6d764b44798166a77b else 0) else (if j = 437 then 0x255ea98deb00534e33015bb6a7540b6bf8f else 0)) else (if j < 439 then (if j = 438 then 0x259c3a19850c111eaf1661366704016f390 else 0) else (if j < 440 then (if j = 439 then 0x2d5ada95b600538e9ad26eb277400275f6d else 0) else (if j = 440 then 0x2f593856232b52cc82d873717720017eb52 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 416 then (if j < 327 then (if j < 215 then (if j < 119 then (if j < 116 then (if j = 78 then 0x800014b1c87f65b95262541ec79a8892e0a else 0) else (if j = 116 then 0x800018a98182160922a2a998e8c56782626 else 0)) else (if j < 133 then (if j = 119 then 0x80001799a27e979a0e7fa757d8bd7487620 else 0) else (if j = 133 then 0x8000186d4f646685e32676a936ee5e5c9fa else 0))) else (if j < 227 then (if j < 220 then (if j = 215 then 0x803ff9fa75a503e46b1980de3894d15a3bb else 0) else (if j = 220 then 0x803ffaf68ba988728edc80dd7874cc5f7bd else 0)) else (if j < 228 then (if j = 227 then 0x803ffa0f049bc133faed845e28c8d75879d else 0) else (if j < 314 then (if j = 228 then 0x803ff93675908d33075f7edfc89cbd5c3b3 else 0) else (if j = 314 then 0x800016b29880cb9db195855d07e1737ceba else 0))))) else (if j < 345 then (if j < 338 then (if j < 331 then (if j = 327 then 0x8000160e248d4cab4e868d1ee7d95c7fe92 else 0) else (if j = 331 then 0x8000179a4d824a4a927c8fdeb7f5527ea90 else 0)) else (if j < 343 then (if j = 338 then 0x8000193e1c68a6461614571ec39ed2966ac else 0) else (if j < 344 then (if j = 343 then 0x800018be575663c6824f511f43b6cb966bd else 0) else (if j = 344 then 0x80001a460b58e2c6b232539e03aad8992b4 else 0)))) else (if j < 363 then (if j < 347 then (if j = 345 then 0x800018ae5d5ee2975605501f33f6c2992ae else 0) else (if j = 347 then 0x800019427d32e018da3354e1c47eae90a84 else 0)) else (if j < 366 then (if j = 363 then 0x800015e22b66a4f92627575ad79609962b2 else 0) else (if j < 378 then (if j = 366 then 0x8000177dee63a1995e305b1bb7e1f494e9d else 0) else (if j = 378 then 0x80001659f060e618c6635cdd97a1f48e2a3 else 0)))))) else (if j < 723 then (if j < 600 then (if j < 525 then (if j < 418 then (if j = 416 then 0x8000164268784b3a1aee8c2067b93782e9e else 0) else (if j = 418 then 0x8000858a997a401e069c8d60e791367f2a9 else 0)) else (if j < 526 then (if j = 525 then 0x800017eadc8a5256464a9b1c69195364ea0 else 0) else (if j = 526 then 0x800018e2a88c15b542429adce9354965e9a else 0))) else (if j < 712 then (if j < 711 then (if j = 600 then 0x800018a67f9614f54659965cb96149652a7 else 0) else (if j = 711 then 0x80001809d071e7f94d96851e049e79a55db else 0)) else (if j < 714 then (if j = 712 then 0x800016499e8da9c9959a8a9bc4f66aa51e4 else 0) else (if j < 719 then (if j = 714 then 0x8005bffc6278ddc70a28785029d9b8a2260 else 0) else (if j = 719 then 0x80001b70c1bbd487f6347f8e8b298c9ca4e else 0))))) else (if j < 771 then (if j < 764 then (if j < 763 then (if j = 723 then 0x80011ea801a91b672e387b8e5a759ea1e63 else 0) else (if j = 763 then 0x80001ae6912be78931467ce3139692aa5c2 else 0)) else (if j < 765 then (if j = 764 then 0x80012ce2c70066a8c566796583b287a79b6 else 0) else (if j < 768 then (if j = 765 then 0x80089cf6d2006758496b7725544e7ba11c2 else 0) else (if j = 768 then 0x80001862425c6729dd50832073fa80aa1cd else 0)))) else (if j < 773 then (if j < 772 then (if j = 771 then 0x800016b2087767899197849d94c276a65dc else 0) else (if j = 772 then 0x800019568339a679a5767d2183fa8eaadc1 else 0)) else (if j < 774 then (if j = 773 then 0x800018366557e48a19668260e41e74ab5c6 else 0) else (if j < 775 then (if j = 774 then 0x8000169e2d74e69a296d881eb48a69a89cd else 0) else (if j = 775 then 0x80001882365da728fd86805f946e84a55d8 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 18 oHint uHint (18+k)) 752 13 := by
  decide +kernel


theorem checked : Rows 18 19 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row018

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
