import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row206

private def oHint (j : Nat) : Nat := (if j < 767 then (if j < 519 then (if j < 514 then (if j = 513 then 0xc395e8c364209ac706865c29339219ffd15 else 0) else (if j < 515 then (if j = 514 then 0xc356086f7c24d766f2ac5ee8832a1bffd2e else 0) else (if j = 515 then 0xc497a8ff721a5e063a825e69038a1bffd12 else 0))) else (if j < 598 then (if j = 519 then 0xc256f8878b19db56ea885de7534e25ffd34 else 0) else (if j < 766 then (if j = 598 then 0xc397a8ab721a99075e9b5fe703921dffd25 else 0) else (if j = 766 then 0x63cd2703ff3d0f692a15b720640cd56abbf else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x6d8af75fff37917a0dbac4e03404a773b98 else 0) else (if j < 779 then (if j = 778 then 0x660b975bff408e49060bbd208414cf653bf else 0) else (if j = 779 then 0x72cba6e7ff3b500a21dcc41fe3c8bb7838a else 0))) else (if j < 781 then (if j = 780 then 0x7309776fff404eb9a9d7cae043e0b66cf91 else 0) else (if j < 782 then (if j = 781 then 0x6b0c6783ff44506855feb85ea3f0e8703b3 else 0) else (if j = 782 then 0x784aa793ff42d138fdc9c69e33bcd278b84 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 352 then (if j < 273 then (if j < 264 then (if j < 248 then (if j < 210 then (if j = 209 then 0x803ff47aa9ced7790947771eb45e62756ed else 0) else (if j < 213 then (if j = 210 then 0x803ff49ee0ba9a6861526f5f2476537c2f7 else 0) else (if j = 213 then 0x803ff4b6cdc995a9712d706094324479f04 else 0))) else (if j < 249 then (if j = 248 then 0x803ffdad2a735a860a6f46e9b87191bbda7 else 0) else (if j < 262 then (if j = 249 then 0x803ffef93c6d16e5428e41288895a2beda9 else 0) else (if j = 262 then 0x803f1ffca3735b95f654432938fd83bc9a4 else 0)))) else (if j < 268 then (if j < 266 then (if j = 264 then 0x803fffb8d67b59646e97442a68c582b69b2 else 0) else (if j < 267 then (if j = 266 then 0x8036affdfe621cf5894dd8a008716e6317a else 0) else (if j = 267 then 0x80372ffdd7665d852572da205879726216c else 0))) else (if j < 270 then (if j < 269 then (if j = 268 then 0x8036bffde36a9d65055ed720f86d795fd74 else 0) else (if j = 269 then 0x80368ffde85bdd25cd67d860b87d795dd78 else 0)) else (if j < 271 then (if j = 270 then 0x80383ffda96f5cb63146d8a0c85d7059198 else 0) else (if j = 271 then 0x80369ffdb6609eb57583db216891745d565 else 0))))) else (if j < 296 then (if j < 288 then (if j < 286 then (if j = 273 then 0x802d25b23a7f001ec2a58a9ec6398e9c657 else 0) else (if j < 287 then (if j = 286 then 0x80371ffde86f9d64fd47d8a1d871775c96d else 0) else (if j = 287 then 0x80373ffdbc651de5697adae1f8857c59167 else 0))) else (if j < 290 then (if j < 289 then (if j = 288 then 0x80365ffdf5615d959949d9e168756e5d576 else 0) else (if j = 289 then 0x8037effdf967db85bd44db6198817b57972 else 0)) else (if j < 295 then (if j = 290 then 0x80362ffdd1659e95ed38d360e8757f5cd89 else 0) else (if j = 295 then 0x800015dd9b9b2556d67c62ddf859d1ca185 else 0)))) else (if j < 308 then (if j < 297 then (if j = 296 then 0x80001589ce9fa6e63e59669e985dc0c8580 else 0) else (if j < 304 then (if j = 297 then 0x80001511d7aa67669227645f988daccc16e else 0) else (if j = 304 then 0x800015b1e29b23a6be6267dea861bfc9579 else 0))) else (if j < 337 then (if j < 332 then (if j = 308 then 0x802ee532257d401ea6e68edec605739d26f else 0) else (if j = 332 then 0x800015fdb89761a74e84645de859d0ca97f else 0)) else (if j < 351 then (if j = 337 then 0x800014f5dca463776e48645fd84db2cb57b else 0) else (if j = 351 then 0x800c847a5595209ffc2e699eb82e02b897b else 0)))))) else (if j < 667 then (if j < 397 then (if j < 355 then (if j < 353 then (if j = 352 then 0x800cf3ee5896640ffc12699fb87a01b7960 else 0) else (if j < 354 then (if j = 353 then 0x800783ea4f97a65fc401661f788205be154 else 0) else (if j = 354 then 0x800a946a5a94289ebc01679fe87a08b8d5d else 0))) else (if j < 356 then (if j = 355 then 0x8007048644976c2de4016620e8de05b8d41 else 0) else (if j < 359 then (if j = 356 then 0x8002749a429a6a7e140162a078be0bbed3d else 0) else (if j = 359 then 0x800013d6419b6d1e000b60dfe8ce13c6925 else 0)))) else (if j < 660 then (if j < 420 then (if j = 397 then 0x8000148e9832a97a1662486714ae72a2e3f else 0) else (if j < 510 then (if j = 420 then 0x80001a4253a85806796586e42a568d740a1 else 0) else (if j = 510 then 0x803ff5ddb58229f66e875c9e8a02c12aaac else 0))) else (if j < 665 then (if j < 664 then (if j = 660 then 0x800018f65c69e45821727b60c8d9cd9b195 else 0) else (if j = 664 then 0x8000192e436f620835877fa0f901cb98185 else 0)) else (if j < 666 then (if j = 665 then 0x8000190e4376e2c8a9477e5fc949df95980 else 0) else (if j = 666 then 0x800019165376e047e98f7fa23925c592186 else 0))))) else (if j < 762 then (if j < 719 then (if j < 668 then (if j = 667 then 0x8000191a6b71e20781877fe1d8f9bd919a1 else 0) else (if j < 714 then (if j = 668 then 0x800018b25d75a3c835567a60b911d097198 else 0) else (if j = 714 then 0x8038ba5801adf4058a0f575b2a13a77c8ce else 0))) else (if j < 754 then (if j < 723 then (if j = 719 then 0x803e863801ed32957230569c8b57d26b48b else 0) else (if j = 723 then 0x8034f99c01beef05fa2d605d79fb4e76101 else 0)) else (if j < 756 then (if j = 754 then 0x80001a2993a41a17e5b5af572ac9b97e95b else 0) else (if j = 756 then 0x80001a3d88949a67c5fcae978aa1bd80555 else 0)))) else (if j < 765 then (if j < 763 then (if j = 762 then 0x800019d9cb9c1739d166b2d7ea81af77180 else 0) else (if j < 764 then (if j = 763 then 0x803ffa1bdc0e2288113cb315c93d5a7da3b else 0) else (if j = 764 then 0x8037aaffa00061c81183a3565919a67d22c else 0))) else (if j < 773 then (if j < 772 then (if j = 765 then 0x8032abb768006437698f9b5898ddb87f219 else 0) else (if j = 772 then 0x803ff95bb304a1a9098aba96e91d6378e1d else 0)) else (if j < 777 then (if j = 773 then 0x803ff8635f305d99fd72bd9778916078e35 else 0) else (if j = 777 then 0x803ffa5fa417a2189523b79578d55f7e641 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 206 oHint uHint (206+k)) 576 1 := by
  decide +kernel


theorem checked : Rows 206 207 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row206

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
