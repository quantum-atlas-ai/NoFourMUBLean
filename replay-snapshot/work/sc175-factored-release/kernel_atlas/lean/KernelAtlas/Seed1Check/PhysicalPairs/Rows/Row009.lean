import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row009

private def oHint (j : Nat) : Nat := (if j < 290 then (if j < 269 then (if j < 266 then (if j < 202 then (if j = 195 then 0xb9d21032ff6f24357790826f69f26200634 else 0) else (if j < 203 then (if j = 202 then 0xa851a006ac8665563b4e8f297b32740b5cf else 0) else (if j = 203 then 0xa214f006a3902407230e8fe78a9e591e9da else 0))) else (if j < 267 then (if j = 266 then 0xc09241a6fc5fa4a47fac77b2c9766800643 else 0) else (if j < 268 then (if j = 267 then 0xc61272a2f75ba3e413aa72329902730066e else 0) else (if j = 268 then 0xbbd1b15ada7164e4a38f84aee9e68600612 else 0)))) else (if j < 286 then (if j < 270 then (if j = 269 then 0xb6d17196c86565b53b8d7f6dba868500613 else 0) else (if j < 271 then (if j = 270 then 0xcc14164a7b76225456e076f1e86e9b0065c else 0) else (if j = 271 then 0xc0537176ee6563c52f927bef79827700655 else 0))) else (if j < 288 then (if j < 287 then (if j = 286 then 0xad532006b78d6435ff4b922a4a7a7d0edcc else 0) else (if j = 287 then 0xb391908eb07be545af778a6acaea95005ed else 0)) else (if j < 289 then (if j = 288 then 0xb113e006d280a3e613628aac8a2a6a0c5f7 else 0) else (if j = 289 then 0xa1d200067d9365269f3593a6fbb6841199b else 0))))) else (if j < 448 then (if j < 445 then (if j < 443 then (if j = 290 then 0xb711a1a6a77225c50385866c1aaaa7005e7 else 0) else (if j < 444 then (if j = 443 then 0xa4b38748b0df620ce8bba0d2f72bff6b0e9 else 0) else (if j = 444 then 0xa27507b8a3eb1ecdb47cb250b6afff700d4 else 0))) else (if j < 446 then (if j = 445 then 0xa573c7f09be4de0cf8caa512f6b3ff6fce4 else 0) else (if j < 447 then (if j = 446 then 0xa532d81c63e75f1d20d39f93a6dfff6e8e9 else 0) else (if j = 447 then 0xa0740710c8ec206cb4a49f11370fff714fa else 0)))) else (if j < 503 then (if j < 456 then (if j = 448 then 0x9ff487a08cf35dfd7496a5d1172fff70cdb else 0) else (if j < 457 then (if j = 456 then 0xa133d7f099f21bfcb8c99d5206c7ff750f6 else 0) else (if j = 457 then 0xa0f53780b0e8de0d5caba851776bff6e4c6 else 0))) else (if j < 505 then (if j < 504 then (if j = 503 then 0xa7b1479474de225c69048f158747ff6a902 else 0) else (if j = 504 then 0xa37207708ce9a08c38ef8e54072bff6fd0e else 0)) else (if j < 506 then (if j = 505 then 0xa333374091e3618cf0d297d377cbff6a0e0 else 0) else (if j = 506 then 0xa373b718b9de618ca0dc9713a7d7ff69cde else 0))))))

private def uHint (j : Nat) : Nat := (if j < 453 then (if j < 206 then (if j < 85 then (if j < 14 then (if j < 12 then (if j < 11 then (if j = 10 then 0x8000171e6a632238560690e3b6361b6c22e else 0) else (if j = 11 then 0x800017564d6162d93dd78d64561e1f6ee29 else 0)) else (if j < 13 then (if j = 12 then 0x8000175df370a0f9560c8be2b6062e71e35 else 0) else (if j = 13 then 0x8000164df38261b8a2298d60b6723a70e2a else 0))) else (if j < 16 then (if j < 15 then (if j = 14 then 0x800017c6a062e0b83dc497a515fe136921f else 0) else (if j = 15 then 0x80001716387ce0b885df9422363e326da1a else 0)) else (if j < 83 then (if j = 16 then 0x8000183e3b6cdda88a029523f5ae1f6ca35 else 0) else (if j < 84 then (if j = 83 then 0x800016ce8d56e59871ea8ce4c67a176ae26 else 0) else (if j = 84 then 0x800016ca295ca7192df184e376862f6f62e else 0))))) else (if j < 110 then (if j < 87 then (if j < 86 then (if j = 85 then 0x800017925e5f254911a58c24f64a276c21e else 0) else (if j = 86 then 0x80001872565ae078bde9916575ae196ba37 else 0)) else (if j < 88 then (if j = 87 then 0x8000193a3a709d69418d942275e22772626 else 0) else (if j < 104 then (if j = 88 then 0x800016b62c7ea3c811e88f1f56be3972e1e else 0) else (if j = 104 then 0x803857f9cdf516d495de5de3bffd2864590 else 0)))) else (if j < 156 then (if j < 154 then (if j = 110 then 0x80001665aa80a778d2106f9b57fa767ba2e else 0) else (if j = 154 then 0x8037de7db87816253a1cffe4f4c1ac58d75 else 0)) else (if j < 164 then (if j = 156 then 0x80378eed716f16d41aa8ffe484eda75e561 else 0) else (if j < 172 then (if j = 164 then 0x80379e759876d8a44e56ffe3d4eda55d572 else 0) else (if j = 172 then 0x8008ec3e7a006bc4da795a699452427c2ab else 0)))))) else (if j < 374 then (if j < 333 then (if j < 300 then (if j < 299 then (if j = 206 then 0x8038261546611f9ffdbe4c9a86f9d1e8df6 else 0) else (if j = 299 then 0x800017c63888c94c660e7e6918c15e92997 else 0)) else (if j < 302 then (if j = 300 then 0x800016be1796815e6a3a7e6918896794d8f else 0) else (if j < 305 then (if j = 302 then 0x800017ba37838a6c5e167fa878916495995 else 0) else (if j = 305 then 0x8000168a238d4accce2e7ee908916f91595 else 0)))) else (if j < 336 then (if j < 335 then (if j = 333 then 0x80001736048d47add6128069187954941a3 else 0) else (if j = 335 then 0x8001e79e3c86401eaa228128e84d55969a2 else 0)) else (if j < 372 then (if j = 336 then 0x800706a21694001e96567ea818357d8fdb1 else 0) else (if j < 373 then (if j = 372 then 0x803b451a10969d2ffc7ca91ca70aa648613 else 0) else (if j = 373 then 0x803f04e9eda75adffc8fabdb56eada475f6 else 0))))) else (if j < 428 then (if j < 415 then (if j < 375 then (if j = 374 then 0x80371456488a9c3ffcb3a0dc276a945360b else 0) else (if j = 375 then 0x803fc58a3f96186ffc7fa71b16e6de4660f else 0)) else (if j < 420 then (if j = 415 then 0x803ff4959ca3998992bed5df5821e08c0a4 else 0) else (if j < 421 then (if j = 420 then 0x80001a963993dc5451eea0a865eac866923 else 0) else (if j = 421 then 0x800019527a8ad00831f3a167f5f6c064532 else 0)))) else (if j < 450 then (if j < 442 then (if j = 428 then 0x800018b2a7a2a7c3c1399bad476e8f41d4e else 0) else (if j = 442 then 0x803b549a2ba3570ffcb4a19b2726d7515ed else 0)) else (if j < 451 then (if j = 450 then 0x803ff51242a0575fe889a05b974efc455ef else 0) else (if j < 452 then (if j = 451 then 0x803ff505e0ac98de191ca7dad73ef349dd5 else 0) else (if j = 452 then 0x803ff5d5f9a09c5e98a3a51cb72edd421fe else 0))))))) else (if j < 593 then (if j < 518 then (if j < 512 then (if j < 455 then (if j < 454 then (if j = 453 then 0x803ff515e59d1c5db131ac9ab73eca481f3 else 0) else (if j = 454 then 0x803ff5ce3a9d93fd514ba219b732f84e5e9 else 0)) else (if j < 511 then (if j = 455 then 0x803ff5da14ac137c118e9e1a778b0e4edbd else 0) else (if j = 511 then 0x803935d7ad6a1f693cf35d3ff5f58754a38 else 0))) else (if j < 514 then (if j < 513 then (if j = 512 then 0x8039f507c368df7b548d5b3ff631865263d else 0) else (if j = 513 then 0x8038a65ba4649c77bd7f607ff5ed8854e29 else 0)) else (if j < 515 then (if j = 514 then 0x803896c7a467d9165de6623ff5e58b57217 else 0) else (if j < 516 then (if j = 515 then 0x8038870ba35f1fe62d985bbff63d8956222 else 0) else (if j = 516 then 0x8038c603b65aa2b835285afff6618153232 else 0))))) else (if j < 585 then (if j < 537 then (if j < 536 then (if j = 518 then 0x8038f63bb16963785ccf57bff645845563b else 0) else (if j = 536 then 0x803ff10256b35b19329dc81577ddd658a5e else 0)) else (if j < 541 then (if j = 537 then 0x80001afe7f8bcda9d94480ed19311d97962 else 0) else (if j < 584 then (if j = 541 then 0x800018f9f494d809c18b876a58e14195969 else 0) else (if j = 584 then 0x8039746fb27f112d68ca64fff5318f53245 else 0)))) else (if j < 587 then (if j < 586 then (if j = 585 then 0x8038e4e7b47057ca9931657ff5818753637 else 0) else (if j = 586 then 0x8038d52fc96e9b7b64a35ebff5cd8b51e44 else 0)) else (if j < 588 then (if j = 587 then 0x8037642f9289c84ffcb666bcb579a354246 else 0) else (if j < 591 then (if j = 588 then 0x8039b453e06fd88da05c5cbff6098b4f647 else 0) else (if j = 591 then 0x8038a5afcc6be0da5c77587ff6298652e48 else 0)))))) else (if j < 674 then (if j < 640 then (if j < 636 then (if j < 618 then (if j = 593 then 0x803a7513ba7c155ca4935abff59d8a53657 else 0) else (if j = 618 then 0x8000190a2568da177a77922e5469e254e83 else 0)) else (if j < 638 then (if j = 636 then 0x8035164a184b7ff7a5438459f3e3787c5e9 else 0) else (if j < 639 then (if j = 638 then 0x8033c6721d49bff7c93380d9d48764791f0 else 0) else (if j = 639 then 0x8033f61618443ff81d4d831a24835879deb else 0)))) else (if j < 658 then (if j < 641 then (if j = 640 then 0x8035d6d5de4b3ff8c9158059941b9478de6 else 0) else (if j = 641 then 0x80366621e34ebff8b1338659e3b38b7b1e0 else 0)) else (if j < 671 then (if j = 658 then 0x803ff5bf346354d6d6ce5e3ff2f5935d2c0 else 0) else (if j < 673 then (if j = 671 then 0x803ff8a57c93b3a6e11941ad2a3a0941e82 else 0) else (if j = 673 then 0x80001c62aa2a21d52631c324147e095a61f else 0))))) else (if j < 683 then (if j < 678 then (if j < 677 then (if j = 674 then 0x80001a5ab9421f65b244b924e49e035d22f else 0) else (if j = 677 then 0x80001bdaad2f1f355659c2a4846a005922f else 0)) else (if j < 680 then (if j = 678 then 0x80001e368416a394a239c86374521358a1c else 0) else (if j < 681 then (if j = 680 then 0x80001db27e1ce104ce64c763f43e0c56e2d else 0) else (if j = 681 then 0x80001bba903a21b4fa42bd64145a145c62f else 0)))) else (if j < 698 then (if j < 684 then (if j = 683 then 0x80001a12994bded5b259b6a4a48a085d63c else 0) else (if j = 684 then 0x80001fce3c06e4947e55c96324421c56e20 else 0)) else (if j < 713 then (if j = 698 then 0x80001b862c4f99667a7d5a634b996879229 else 0) else (if j < 714 then (if j = 713 then 0x80001eca492063d3b261c6e3a3fe1f5862c else 0) else (if j = 714 then 0x80080ffe0a0de6249e3fbd2205061e5fa0d else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 9 oHint uHint (9+k)) 768 6 := by
  decide +kernel


theorem checked : Rows 9 10 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row009

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
