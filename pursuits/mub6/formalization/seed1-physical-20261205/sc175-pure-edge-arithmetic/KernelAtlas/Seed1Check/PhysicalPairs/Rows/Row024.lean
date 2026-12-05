import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row024

private def oHint (j : Nat) : Nat := (if j < 425 then (if j < 237 then (if j < 233 then (if j < 231 then (if j < 230 then (if j = 229 then 0x2661e3ca977fbff31db728a0ed99ad2b77c else 0) else (if j = 230 then 0x21a4a2a6a680bff37dd42b629c819924bcd else 0)) else (if j < 232 then (if j = 231 then 0x26a2e2c2ba83fff365b32aa2ecbda5273a4 else 0) else (if j = 232 then 0x22a262d6e7833ff2dda621a09cf5c22bbad else 0))) else (if j < 235 then (if j < 234 then (if j = 233 then 0x20e2d2da81847ff365e32d9f9d3d9d29fad else 0) else (if j = 234 then 0x28a092626190bff3c1d735a05d859827b7e else 0)) else (if j < 236 then (if j = 235 then 0x2221b2b2a58c7ff331b8295d8d9dbd2d798 else 0) else (if j = 236 then 0x2760418e4999bff415eb3b9dcda59928f83 else 0)))) else (if j < 241 then (if j < 239 then (if j < 238 then (if j = 237 then 0x2a5f12c67595bff35db1315d8e39b92db54 else 0) else (if j = 238 then 0x41ef1f2598b3d613edd119e7ff58c103ff else 0)) else (if j < 240 then (if j = 239 then 0x2163f13e86893ff3fe0b36216c198324be7 else 0) else (if j = 240 then 0x20e510fac6887ff3d1ea2f229bb59223bfc else 0))) else (if j < 423 then (if j < 265 then (if j = 241 then 0x2163a16a766c382486df2ee23bad842b3ff else 0) else (if j = 265 then 0x25e3b0069f8cbc04ba403060dbbda22efd9 else 0)) else (if j < 424 then (if j = 423 then 0x48e45866c800618a4e807a330988475deb5 else 0) else (if j = 424 then 0x4ba3a896bb0061aa8a6f7eb0e9705062ab0 else 0))))) else (if j < 433 then (if j < 429 then (if j < 427 then (if j < 426 then (if j = 425 then 0x4ae4486eac0061fa6a8f7ab3597c545f2a0 else 0) else (if j = 426 then 0x42a218fe7f005f0b528d7db2997c1d62ac9 else 0)) else (if j < 428 then (if j = 427 then 0x3fa2390675005e1b96927e73c980035fed7 else 0) else (if j = 428 then 0x4360a96a7f005dfb827284b0297812666d2 else 0))) else (if j < 431 then (if j < 430 then (if j = 429 then 0x47e268ee7d00607b16897e31a9683f646b1 else 0) else (if j = 430 then 0x4462690e6f005f9b668b7f32e96c2062abf else 0)) else (if j < 432 then (if j = 431 then 0x41dfe9964206dd1c1e728730093c016b2d6 else 0) else (if j = 432 then 0x3edfd98e2304dcfc12a380b2f94801682cb else 0)))) else (if j < 437 then (if j < 435 then (if j < 434 then (if j = 433 then 0x459d9a362d005d1c0e7d8a6e89341171aba else 0) else (if j = 434 then 0x425dda1a0f049bfc469688f0a930016cac3 else 0)) else (if j < 436 then (if j = 435 then 0x431d0a59dc0b1c1c928b8b2fb8ec01736bf else 0) else (if j = 436 then 0x41dd79f2101319cc727a8cae291c016fad8 else 0))) else (if j < 439 then (if j < 438 then (if j = 437 then 0x3fdd79d5fb17595c7a8c886f19080171ad8 else 0) else (if j = 438 then 0x429b3a49ad2217cce28f902de8a801772cf else 0)) else (if j < 440 then (if j = 439 then 0x465a4aadce16d94cd66c95aba8bc017cec0 else 0) else (if j = 440 then 0x49170925df3dd7ebde729de7e85001916a7 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 421 then (if j < 221 then (if j < 134 then (if j < 119 then (if j = 116 then 0x80001919768453b8cec2c91da914d77b1f2 else 0) else (if j < 133 then (if j = 119 then 0x800018059b809549c29bc5dcc8f4ea80dea else 0) else (if j = 133 then 0x800018dd495a6635cb4392ef27a1eb4c1ad else 0))) else (if j < 137 then (if j < 135 then (if j = 134 then 0x800019498a6923a5a2dc946dc791e4529b1 else 0) else (if j = 135 then 0x800018f9936522c612eb912e2795e753daf else 0)) else (if j < 192 then (if j = 137 then 0x8000181d3a71e78632f48f6da7b5f84d5bf else 0) else (if j = 192 then 0x800018bda361260596e3946e078de8521ab else 0)))) else (if j < 326 then (if j < 227 then (if j = 221 then 0x803f4752878f8ee4475eac247a64014cb3a else 0) else (if j < 313 then (if j = 227 then 0x803ffa12d49a83a44ae4aba1ea3c344f72f else 0) else (if j = 313 then 0x8000160e948a4d6f5d16a11fc8f4ed6d29e else 0))) else (if j < 366 then (if j < 363 then (if j = 326 then 0x800017ce4e7a0f385acea8224908b97626d else 0) else (if j = 363 then 0x80001715f56e63f8aa2076dc28ed978ca61 else 0)) else (if j < 418 then (if j = 366 then 0x800018d5b06ae018f22f7a9cd9317f8d24c else 0) else (if j = 418 then 0x8002a61a8b79001d0ec7a2a24850d07a28d else 0))))) else (if j < 671 then (if j < 526 then (if j < 522 then (if j = 421 then 0x800018763f7dc3a91f2ca9a21890bb7ce70 else 0) else (if j < 525 then (if j = 522 then 0x8000182ae28854d63a16b11e999cfa5e277 else 0) else (if j = 525 then 0x80001866e68a5145b654b29e39d4e659e8e else 0))) else (if j < 600 then (if j < 584 then (if j = 526 then 0x8000194ab88c94a49e4fb3deda00d45aa84 else 0) else (if j = 584 then 0x80385c65bb8240ecd9dbffda85b95d8c95d else 0)) else (if j < 670 then (if j = 600 then 0x800019128c9713e4a666af5eaa40d258e92 else 0) else (if j = 670 then 0x80001a0233662068d57aafa905f1bb8615e else 0)))) else (if j < 763 then (if j < 719 then (if j < 714 then (if j = 671 then 0x8000197e4a50a809a12cada8c5d9d48ad45 else 0) else (if j = 714 then 0x8000bffc32925ce70e048ed26bdd259322d else 0)) else (if j < 723 then (if j = 719 then 0x80001a6cd7d154d7ea0c8c926c71368d21a else 0) else (if j = 723 then 0x80001d680ac59ae74e1290929c2d1e8fa23 else 0))) else (if j < 765 then (if j < 764 then (if j = 763 then 0x80001b52892da569254e85a934aa3997599 else 0) else (if j = 764 then 0x8000dd6ac4006488b16c842ba4c22d94d88 else 0)) else (if j < 768 then (if j = 765 then 0x80071d76c60065e8416c7faa150a3a92d9d else 0) else (if j = 768 then 0x800018ce3d5c6539d95789a684ee2f98da7 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 24 oHint uHint (24+k)) 752 7 := by
  decide +kernel


theorem checked : Rows 24 25 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row024

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
