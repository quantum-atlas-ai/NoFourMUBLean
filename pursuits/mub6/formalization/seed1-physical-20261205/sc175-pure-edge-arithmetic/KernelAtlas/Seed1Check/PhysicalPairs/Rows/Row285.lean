import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row285

private def oHint (j : Nat) : Nat := (if j < 586 then (if j < 513 then (if j < 465 then (if j < 461 then (if j = 460 then 0x763554687392db9ffe667a059fae1376de9 else 0) else (if j < 464 then (if j = 461 then 0x6eb5d4e4329bdbcffe6172c6fff9f6781f4 else 0) else (if j = 464 then 0x74f4e43c75921b5ffe7677c6ff52027b5f2 else 0))) else (if j < 508 then (if j = 465 then 0x7274b4a05595daeffe737706df8e21725ee else 0) else (if j < 509 then (if j = 508 then 0x75b574e46592dabffe6273863f720b7aa00 else 0) else (if j = 509 then 0x72f5548c468f5c5ffe8b75c74f260676e0e else 0)))) else (if j < 519 then (if j < 514 then (if j = 513 then 0xd42bfde57d614a8e2d51c0534638daffd5f else 0) else (if j < 517 then (if j = 514 then 0xda2ccdfd815a8b0e4155c6d3460cfcffd2f else 0) else (if j = 517 then 0xd8af9e654462cb7e993ad31205dc95ffd82 else 0))) else (if j < 584 then (if j = 519 then 0xe6708e795353889f755ae0d06618e9ffd05 else 0) else (if j < 585 then (if j = 584 then 0xc5698ca59d77886ffcd4ac94b62ce4f69b5 else 0) else (if j = 585 then 0xc96a0d2196698c4e7918ae556638dbffd84 else 0))))) else (if j < 598 then (if j < 590 then (if j < 587 then (if j = 586 then 0xcd2bcda5756f896f050aba937620abffda7 else 0) else (if j < 589 then (if j = 587 then 0xc029dca18382049ffd01ae94b654e3eb9d1 else 0) else (if j = 589 then 0xcce9ad41a2640ecdf911b21665c8f3ffd6b else 0))) else (if j < 595 then (if j = 590 then 0xcdeb7d6d7e664f1e3110bc965594c0ffd81 else 0) else (if j < 596 then (if j = 595 then 0xcfeb3d69865e8ffdcd32bdd71594ddffd53 else 0) else (if j = 596 then 0xd56d3de57861ccfe4925c494559ccfffd6e else 0)))) else (if j < 643 then (if j < 641 then (if j = 598 then 0xd66e4e0161534dbdad8ac7d4d64ce8ffd15 else 0) else (if j < 642 then (if j = 641 then 0x410b406cceb49b1a77da36157ffd9a8523a else 0) else (if j = 642 then 0x3f8990ccc0b099da77f22b952ffd858a668 else 0))) else (if j < 708 then (if j < 707 then (if j = 643 then 0x444ab104caac1b8a9fc73196cffda58ae14 else 0) else (if j = 707 then 0x47cae00518b25d19e3b83d544f9d7e88255 else 0)) else (if j < 709 then (if j = 708 then 0x4e8790b4efa79dbab79d31d5affd99989f9 else 0) else (if j = 709 then 0x4c09700501ad1eba77a63c95cf818b8e222 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 440 then (if j < 301 then (if j < 294 then (if j < 289 then (if j < 287 then (if j = 286 then 0x803ffd057794a23421cf6e953905d5aa638 else 0) else (if j < 288 then (if j = 287 then 0x803ffc792b836694b6156997d961bbb0a0c else 0) else (if j = 288 then 0x803ffd199473e514b5dc72150935b7aca33 else 0))) else (if j < 290 then (if j = 289 then 0x803ffc8d8d951e9571bb6b95b955f0a4a24 else 0) else (if j < 293 then (if j = 290 then 0x803ffe3d5a7ce6a4bd8e6996e9c1cbaae0c else 0) else (if j = 293 then 0x80001b7d3e61e4166280c61826c71839db8 else 0)))) else (if j < 297 then (if j < 295 then (if j = 294 then 0x80001bb983646994aa35c597e6bf053bdcd else 0) else (if j < 296 then (if j = 295 then 0x80001bcd62636df559e1c497b6ab043cdd8 else 0) else (if j = 296 then 0x80001b95a269efa44dbdc1d766c2fd3e5e6 else 0))) else (if j < 299 then (if j < 298 then (if j = 297 then 0x80001ac9ab786de53990bb98471ee0469d6 else 0) else (if j = 298 then 0x80001a657e7726c67dfeba58c73ef3449bc else 0)) else (if j < 300 then (if j = 299 then 0x80001acd8c6921f6865ac0d8a707013f9b6 else 0) else (if j = 300 then 0x80001a215c7157c86ac0bfd90727163d99d else 0))))) else (if j < 334 then (if j < 304 then (if j < 302 then (if j = 301 then 0x80001b05846567a5a23fbf5816eb0c3ddca else 0) else (if j < 303 then (if j = 302 then 0x80001b5d6b59def692c2c5d826c71c399b4 else 0) else (if j = 303 then 0x80001bf5724e28b5a261c7d786931838dcc else 0))) else (if j < 332 then (if j = 304 then 0x80001b19be63abd56dd0c097f6e2f041dd5 else 0) else (if j < 333 then (if j = 332 then 0x80001b45895f29866df0c35826cef740dc9 else 0) else (if j = 333 then 0x80001a39666fa0b8163cbc98f72efe435ab else 0)))) else (if j < 363 then (if j < 335 then (if j = 334 then 0x80001a9d8d60a7f71601bd5866faff421c4 else 0) else (if j < 360 then (if j = 335 then 0x80001aa57a625ac84a95c2d8d6fb0b3e5a7 else 0) else (if j = 360 then 0x803ff75b3a52970c052aa711a8563e4d6bb else 0))) else (if j < 398 then (if j < 366 then (if j = 363 then 0x803ff5f31655db9c952eac92f85e1a4bab7 else 0) else (if j = 366 then 0x803ff7331942da9c454ba292e8423744ee6 else 0)) else (if j < 399 then (if j = 398 then 0x803d4f4502a45316f5b4ffd875caa81c1f3 else 0) else (if j = 399 then 0x803c6f913c8655a76599ffd865fa8d20def else 0)))))) else (if j < 546 then (if j < 484 then (if j < 480 then (if j < 477 then (if j = 440 then 0x80001851339a5faa75b6705d3a326aaecbe else 0) else (if j < 478 then (if j = 477 then 0x803e4fc4fb921457ada3ffd935d28f1edf1 else 0) else (if j = 478 then 0x803cdf7d00909726ddbbffd955fa901ddea else 0))) else (if j < 481 then (if j = 480 then 0x803caffce8895897d17eff19e5ea8119e04 else 0) else (if j < 482 then (if j = 481 then 0x803e4f30dcaa538699d6ffd945c6a51a9f0 else 0) else (if j = 482 then 0x803e4fd4b696179751b6ffda65da8819df7 else 0)))) else (if j < 532 then (if j < 486 then (if j = 484 then 0x803d6ffd0386940815a6fc99d5f2761e206 else 0) else (if j < 531 then (if j = 486 then 0x803f8fb4e8a250676dc8ffd955a68b1ce07 else 0) else (if j = 531 then 0x803a221df9cf6be8c5599699fd4bec004d3 else 0))) else (if j < 535 then (if j < 533 then (if j = 532 then 0x803a03317cd06dd7e1a5961a6d27ec004d3 else 0) else (if j = 533 then 0x8039c231afd0ecb8b590959a2d23ed004db else 0)) else (if j < 544 then (if j = 535 then 0x803ad3a5a2d36b07a19492d9adb7df004d6 else 0) else (if j = 544 then 0x803b73592ed56fd8858d92dadd17e2004e6 else 0))))) else (if j < 553 then (if j < 549 then (if j < 547 then (if j = 546 then 0x8039945565cdad083975929acd3bdc004e7 else 0) else (if j < 548 then (if j = 547 then 0x803a34c939cf6cd6f5d0929a2d6fe5004d9 else 0) else (if j = 548 then 0x803b060cb8d16d760e2690da9d53ec004d6 else 0))) else (if j < 551 then (if j < 550 then (if j = 549 then 0x803b73f111d7ae9739df93da9d4fe6004d3 else 0) else (if j = 550 then 0x803a33c941d32c67c1ce925a2d67e8004da else 0)) else (if j < 552 then (if j = 551 then 0x803a254540cfea1769b78ed9edbbda004e7 else 0) else (if j = 552 then 0x8038f644dec86c06f1f88fdabd37e4004e9 else 0)))) else (if j < 632 then (if j < 630 then (if j = 553 then 0x803b9698a3d3aad68e1a8c9a3db7dd004e4 else 0) else (if j < 631 then (if j = 630 then 0x80001952339651c4aae59fa7a9e58170d52 else 0) else (if j = 631 then 0x80001a4a277b17a62e60a02799b5926f553 else 0))) else (if j < 758 then (if j < 744 then (if j = 632 then 0x8000172223a8caa816c49b682a018d74138 else 0) else (if j = 744 then 0x800019510784dfe3d39a7c15aa7ec184d51 else 0)) else (if j < 779 then (if j = 758 then 0x8000194d098a9e845f757dd63a8abc84148 else 0) else (if j = 779 then 0x8000158a1888622c692867ded9568a9ed19 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 285 oHint uHint (285+k)) 496 2 := by
  decide +kernel


theorem checked : Rows 285 286 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row285

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
