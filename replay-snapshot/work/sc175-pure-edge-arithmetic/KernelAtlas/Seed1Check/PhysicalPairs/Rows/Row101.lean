import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row101

private def oHint (j : Nat) : Nat := (if j < 636 then (if j < 391 then (if j < 382 then (if j < 380 then (if j = 379 then 0x4a502419a2ffe1536260327857cb1018a2d else 0) else (if j < 381 then (if j = 380 then 0x48d05419c8ffe173623a32b8478f1a1d221 else 0) else (if j = 381 then 0x4d0f245dd9ffe3a1f64c2ffa776ef421627 else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x50ccd3a5dfffde930e81317c979adc12646 else 0) else (if j = 383 then 0x4c4ed405fdffe1b2aa3432ba174f0420a1d else 0)) else (if j < 390 then (if j = 389 then 0x471263cd95ffdfc482553974880f4816e0e else 0) else (if j = 390 then 0x4810a3a5b1ffdf7492453a75c7df4a16a01 else 0)))) else (if j < 394 then (if j < 392 then (if j = 391 then 0x485113c9d4ffe2d306453576e7b3301da0b else 0) else (if j < 393 then (if j = 392 then 0x4811f341aeffe1c41a5c3d73e81f5e185e8 else 0) else (if j = 393 then 0x4711c40db5ffe4435a2738b487e362209dc else 0))) else (if j < 396 then (if j < 395 then (if j = 394 then 0x4c0e83d994ffe033de7234b8e7fb1e1261a else 0) else (if j = 395 then 0x4d0f93c1a2ffe20316803677c8032216211 else 0)) else (if j < 397 then (if j = 396 then 0x4bcee335d0ffdd744e7237b897d71c10228 else 0) else (if j = 397 then 0x43cda3b608ffe283021b2e3a67635b159fa else 0))))) else (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0x51703e06a25ac22a61d874f4d005ea6d71d else 0) else (if j < 638 then (if j = 637 then 0x4eacacf29a6e0019ee166cb240de016932d else 0) else (if j = 638 then 0x61f33ef2a34888cb95308b320005aa812e0 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x57320e86c246079abd7b7af48005ce73b0b else 0) else (if j = 640 then 0x4f6e5daac761001acdbb71723081ef6b338 else 0)) else (if j < 642 then (if j = 641 then 0x482c2cbaac6a00196a3f63f390c60e62f4e else 0) else (if j = 642 then 0x4b2b7c52a56e00195e5466f251321363337 else 0)))) else (if j < 707 then (if j < 644 then (if j = 643 then 0x4a68eb96a0790018fa7461f031c61d62b42 else 0) else (if j < 645 then (if j = 644 then 0x4ca82b3ea17c8018ce8562ef323a2162730 else 0) else (if j = 645 then 0x55713e26b655026af1b07d337005e06fb11 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x4f2c2cca756ec019be4a6d32a0d20b6df0f else 0) else (if j = 708 then 0x4fa63ac288818018e2a264ad928a2769b0e else 0)) else (if j < 710 then (if j = 709 then 0x4b687b5a787a8018daa7633091b22267b25 else 0) else (if j = 710 then 0x40a5580ec38400165ba65271620a3f5a765 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 223 then (if j < 147 then (if j < 125 then (if j < 118 then (if j < 114 then (if j < 113 then (if j = 112 then 0x803ff397483025a836924b79529a1479280 else 0) else (if j = 113 then 0x803ff2d31e1fa56992de4eb8c2ee1379a65 else 0)) else (if j < 116 then (if j = 114 then 0x803ff2434226ad49465650f792ca047b680 else 0) else (if j < 117 then (if j = 116 then 0x803ff59f9b2f5f06869a4539829a2e77287 else 0) else (if j = 117 then 0x803ff3bf643a5e18b6a14a3992822776e7f else 0)))) else (if j < 121 then (if j < 119 then (if j = 118 then 0x803ff4f3681d5f4802de48f912ea2a77e6a else 0) else (if j = 119 then 0x803ff3cf9436a327ca684cb7f2a21f7768c else 0)) else (if j < 122 then (if j = 121 then 0x803ff30ae320ab0b0e4b4d38d2aa0c7be78 else 0) else (if j < 124 then (if j = 122 then 0x803fc417010069da4ab24d78032a137ba5f else 0) else (if j = 124 then 0x803ff2fb5229281a2e294e77a2ae157a285 else 0))))) else (if j < 142 then (if j < 127 then (if j < 126 then (if j = 125 then 0x803ff5bb5c0de2a9426f457912d22d79278 else 0) else (if j = 126 then 0x803ff4c73a0a2b398e4049f822e2157be7c else 0)) else (if j < 139 then (if j = 127 then 0x803ff3d376192828ce694ef6d3021979e78 else 0) else (if j < 140 then (if j = 139 then 0x80001822528719588dcf8729376df65c60d else 0) else (if j = 140 then 0x800018a6818d577845958969b781db5a219 else 0)))) else (if j < 144 then (if j < 143 then (if j = 142 then 0x800017125598d447e64485699b11084e254 else 0) else (if j = 143 then 0x8000162e3b8d5499267784a9cb5cf14aa64 else 0)) else (if j < 145 then (if j = 144 then 0x800018f66b8754d7bdfe8b2a67cddf4ea20 else 0) else (if j < 146 then (if j = 145 then 0x8000192e4c831706fa2e8dea67e1dc4ee12 else 0) else (if j = 146 then 0x8000188e7094d62761df8aea67e1d952612 else 0)))))) else (if j < 199 then (if j < 162 then (if j < 151 then (if j < 148 then (if j = 147 then 0x8000184e268e1a87fde78a68c799fc5c1f7 else 0) else (if j = 148 then 0x8000183e4e8edae761e08a69b79de65bdfe else 0)) else (if j < 157 then (if j = 151 then 0x800017721e925488865587e8fb210d4b654 else 0) else (if j < 158 then (if j = 157 then 0x800016663d4d218806df5da905423999e09 else 0) else (if j = 158 then 0x8000156a415ea3a8ae885f68d5224395612 else 0)))) else (if j < 168 then (if j < 166 then (if j = 162 then 0x800015b6595da277faa35ea935223896617 else 0) else (if j = 166 then 0x80001b0ec2179de6d68477e9f49de48625a else 0)) else (if j < 196 then (if j = 168 then 0x800019aecc265e67566f78e88499ed89657 else 0) else (if j < 197 then (if j = 196 then 0x80001682819d1019121f8429eb74f94ee48 else 0) else (if j = 197 then 0x800015824ba11808b62182297b60ed54654 else 0))))) else (if j < 217 then (if j < 201 then (if j < 200 then (if j = 199 then 0x800014d24a93561a52428269dbacd751258 else 0) else (if j = 200 then 0x800015d20b9419e936488428eb4cf051a5e else 0)) else (if j < 204 then (if j = 201 then 0x800016a678831189ce49866aab38f74b24f else 0) else (if j < 205 then (if j = 204 then 0x800015e22081d3fab27f85a97ba4e548e63 else 0) else (if j = 205 then 0x800017826f8e103906338829fb1d0d4b245 else 0)))) else (if j < 220 then (if j < 218 then (if j = 217 then 0x80001a0a675f5f58a57978e0d59e0aa81fb else 0) else (if j < 219 then (if j = 218 then 0x80001aee3b6c1c47ed987ea055d205a6dea else 0) else (if j = 219 then 0x80001b165b78d9a7b5728220e5a607a49e5 else 0))) else (if j < 221 then (if j = 220 then 0x80001bda9f669df7c4fc8221b53a11a71dc else 0) else (if j < 222 then (if j = 221 then 0x80001932b35aa128297878a1457207a560c else 0) else (if j = 222 then 0x80001982c54ba3687d547661954e0fa8e04 else 0))))))) else (if j < 526 then (if j < 264 then (if j < 247 then (if j < 226 then (if j < 224 then (if j = 223 then 0x80001ac6c248dd18fd5576e15559ffada02 else 0) else (if j = 224 then 0x80001aea955b1848d18a7a20c591f7ab602 else 0)) else (if j < 227 then (if j = 226 then 0x80001acae9505d7891247a61950e08acdfa else 0) else (if j < 243 then (if j = 227 then 0x80001b4acb6058e84d3c7fa0b50e0eae5e8 else 0) else (if j = 243 then 0x80001a16ad415de6d6327568950de687a56 else 0)))) else (if j < 250 then (if j < 249 then (if j = 247 then 0x80001ade9f34218606397728a509e986a52 else 0) else (if j = 249 then 0x80001a7eed2e1d463e537a28e491da88266 else 0)) else (if j < 254 then (if j = 250 then 0x80001b8a991a1fc702597728d4d5de89a57 else 0) else (if j < 259 then (if j = 254 then 0x80001b6a1a35a0d70e5f72a9654df58523f else 0) else (if j = 259 then 0x80001c1268342095565e766954edf088244 else 0))))) else (if j < 520 then (if j < 511 then (if j < 292 then (if j = 264 then 0x80001c1e6f35df44d2837829446df78f639 else 0) else (if j = 292 then 0x803ffb999194a20a288d3426f951ef51736 else 0)) else (if j < 512 then (if j = 511 then 0x800018da0158eaf95d5e95e4f6369b78152 else 0) else (if j < 518 then (if j = 512 then 0x800017da37582edb2cba9565464a9979548 else 0) else (if j = 518 then 0x80001931e55a71a79d6392e435feb17895d else 0)))) else (if j < 523 then (if j < 522 then (if j = 520 then 0x8031f377ff851a498d16913068d1935c18b else 0) else (if j = 522 then 0x8033942bff859cb938d692b189157a5a583 else 0)) else (if j < 524 then (if j = 523 then 0x8034535fff825cb939149372f91d7a58d6c else 0) else (if j < 525 then (if j = 524 then 0x8034e347ff911e08a0ef93b2d8f17159d7d else 0) else (if j = 525 then 0x8033b35bff881a5931269431e911875956f else 0)))))) else (if j < 573 then (if j < 566 then (if j < 547 then (if j < 544 then (if j = 526 then 0x8037140bff8b9f1860d4953439415f59d5f else 0) else (if j = 544 then 0x803ffc017c8a14e7d2173e27d84ad97bdaa else 0)) else (if j < 549 then (if j = 547 then 0x803ffe39f1804c5592543c69a89ad178599 else 0) else (if j < 550 then (if j = 549 then 0x803ffcfdda8f0e86862040ea380ed18157d else 0) else (if j = 550 then 0x803ffd21d28348b76e713ea9d836eb76994 else 0)))) else (if j < 568 then (if j < 567 then (if j = 566 then 0x8000154afe905a7909814e9ed925ba7a6e7 else 0) else (if j = 567 then 0x800016a726985678594c4c9e3951c278aea else 0)) else (if j < 569 then (if j = 568 then 0x800015a3389ed9c84d30479f3965bf77af0 else 0) else (if j < 571 then (if j = 569 then 0x8000160f019857589d794dde2935bd7c6e5 else 0) else (if j = 571 then 0x800015c6d1a45c47e96c4bdf0955c37b6d5 else 0))))) else (if j < 600 then (if j < 586 then (if j < 574 then (if j = 573 then 0x8000165edca7dcb729564b5f1975c778ad6 else 0) else (if j = 574 then 0x800015df039d1b97a9694bdea951c9786e2 else 0)) else (if j < 588 then (if j = 586 then 0x8000180e115a2a3cacb398e566329b7893f else 0) else (if j < 591 then (if j = 588 then 0x8000172a4a59ac7de443986566429a7b136 else 0) else (if j = 591 then 0x800018c9e157722a38df956465eab67b548 else 0)))) else (if j < 606 then (if j < 601 then (if j = 600 then 0x80367323ff94de582d0095f44925645656a else 0) else (if j < 605 then (if j = 601 then 0x8038941bff8860e7f8d995b6d9b14054d4a else 0) else (if j = 605 then 0x803a034fff976256f0f795b859793955142 else 0))) else (if j < 682 then (if j = 606 then 0x803a037fff9921f71ce196b7b98d3752d4d else 0) else (if j < 685 then (if j = 682 then 0x803942ab2f4ad81f15ab7ed5b62579ffdb0 else 0) else (if j = 685 then 0x803903eaf243980ef5c07dd5c6316fffdba else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 101 oHint uHint (101+k)) 672 10 := by
  decide +kernel


theorem checked : Rows 101 102 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row101

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
