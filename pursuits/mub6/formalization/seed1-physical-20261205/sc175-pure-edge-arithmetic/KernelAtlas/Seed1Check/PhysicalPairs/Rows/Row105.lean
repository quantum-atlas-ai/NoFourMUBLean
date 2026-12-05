import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row105

private def oHint (j : Nat) : Nat := (if j < 265 then (if j < 235 then (if j < 232 then (if j < 230 then (if j = 229 then 0x29e1f432718ffff2f58a2a5d7ce2032fb79 else 0) else (if j < 231 then (if j = 230 then 0x2525430a8f91fff325a32d5f6ba9e8283d3 else 0) else (if j = 231 then 0x2a22a3568294fff355842c5f5c39fb2ab99 else 0))) else (if j < 233 then (if j = 232 then 0x26227362b394fff2b57b241d6c52132efa8 else 0) else (if j < 234 then (if j = 233 then 0x24a3d32e79943ff2f9b3305c8c45ec2d3b9 else 0) else (if j = 234 then 0x2ba0b2ce3f9ffff391ad371cdcddee2af7a else 0)))) else (if j < 238 then (if j < 236 then (if j = 235 then 0x25a253168c9c3ff2d98d2c5a7cc20b30b9d else 0) else (if j < 237 then (if j = 236 then 0x2a2111e23ca7fff3b5c23e1abccde52bb8c else 0) else (if j = 237 then 0x2d5f033e47a3bff34d8c32da2da60e30f4d else 0))) else (if j < 240 then (if j < 239 then (if j = 238 then 0xa5fb26e339f3dd10e99185bfee1dc11bff else 0) else (if j = 239 then 0x24e5217e7a997ff391e1395e8b29cc273f6 else 0)) else (if j < 241 then (if j = 240 then 0x24e5d16ea49a7fb381be331faae5da26bff else 0) else (if j = 241 then 0x256431ba4b7eb85446b73560dafdb429fff else 0))))) else (if j < 430 then (if j < 425 then (if j < 423 then (if j = 265 then 0x22e3f00670a03e9446152f9efb99d526ff3 else 0) else (if j < 424 then (if j = 423 then 0x47a5484ac80060ba8a8670f1c8fc8b5d6d2 else 0) else (if j = 424 then 0x4a64687aba0060face7276af78ec9262aca else 0))) else (if j < 426 then (if j = 425 then 0x49e5a836ad00614a8a9e6eb2a8f89d5debc else 0) else (if j < 429 then (if j = 426 then 0x406378c280005ddb969c71b188d86d60eef else 0) else (if j = 429 then 0x4623d8aa7e005fab4e997270c8d48c62ad2 else 0)))) else (if j < 434 then (if j < 432 then (if j = 430 then 0x422428ca6d005eab92a1717228e072602e2 else 0) else (if j < 433 then (if j = 432 then 0x38a2492a29005b6c5ed06df368ac5162302 else 0) else (if j = 433 then 0x41df79da32005bac46967d6dc8ac666bee3 else 0))) else (if j < 437 then (if j < 435 then (if j = 434 then 0x3b6059c612005a4c8ac376b128b84e64efa else 0) else (if j = 435 then 0x381fba09dd005a1d16c977f1387c3969305 else 0)) else (if j < 439 then (if j = 437 then 0x2cdfa9b2030195adb2d376b1e8780166744 else 0) else (if j = 439 then 0x339c1aa9cd02159e0ab1872de8540170724 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 416 then (if j < 340 then (if j < 314 then (if j < 133 then (if j < 119 then (if j = 116 then 0x800018c97e8155f95696bdd569955b851da else 0) else (if j = 119 then 0x800017ad9f7d97aa4e70bb5479816a8a5d4 else 0)) else (if j < 227 then (if j = 133 then 0x80001891535fe69603218468f796415c5bb else 0) else (if j = 227 then 0x803fea4f039e0013fae6a51989dcc051354 else 0))) else (if j < 331 then (if j < 327 then (if j = 314 then 0x8000171283848cad119d9b5998cd7d75e73 else 0) else (if j = 327 then 0x8000166a11914d6afe7ea19b48c5687964d else 0)) else (if j < 338 then (if j = 331 then 0x800017e63c868ada4a75a4db28dd5d7864b else 0) else (if j < 339 then (if j = 338 then 0x800019160f6ba6f62a0c691e649eb190264 else 0) else (if j = 339 then 0x80001a8a1e5fe5b4e237689e3426cd8f271 else 0))))) else (if j < 344 then (if j < 342 then (if j < 341 then (if j = 340 then 0x80001a62525da3d5820b639ee44ec990a6b else 0) else (if j = 341 then 0x8000185df860e9d656446a1dd4aeb28f269 else 0)) else (if j < 343 then (if j = 342 then 0x80001946254b2706b649631e049ec09126f else 0) else (if j = 343 then 0x80001892495a64a68e44645ea4b2a990273 else 0))) else (if j < 346 then (if j < 345 then (if j = 344 then 0x80001a1dfd5ce3a6be28665db4a2b69266b else 0) else (if j = 345 then 0x800018864e62638761fd635eb4f29f92a64 else 0)) else (if j < 363 then (if j = 346 then 0x80001a06254da186b666631df49ab091a7e else 0) else (if j < 366 then (if j = 363 then 0x800016a1ff702548de0a765758a9e790662 else 0) else (if j = 366 then 0x80001855bd6ce1a922177a9828f5d18fa4c else 0)))))) else (if j < 723 then (if j < 600 then (if j < 525 then (if j < 418 then (if j = 416 then 0x8000169e567c8bd9c6e6a05ca8a1447ce5b else 0) else (if j = 418 then 0x800015ea877e009dae969f1d385d4379277 else 0)) else (if j < 526 then (if j = 525 then 0x8000183edd8812064645af1a895d5762e61 else 0) else (if j = 526 then 0x8000191aae8a9555463caf1b19814a63a5a else 0))) else (if j < 712 then (if j < 711 then (if j = 600 then 0x800018e28694d4954653aa9ad9b14962a6a else 0) else (if j = 711 then 0x800017ddbe7467f961a38e1c953e7ba19b3 else 0)) else (if j < 714 then (if j = 712 then 0x800016158b9029f9ada6941a358a6fa19bb else 0) else (if j < 719 then (if j = 714 then 0x80036ffc5583dcd71615890d6ad1a89f227 else 0) else (if j = 719 then 0x80001aecd4c713f7fe1c8b4dbbd9849721c else 0))))) else (if j < 771 then (if j < 764 then (if j < 763 then (if j = 723 then 0x80001e2404b89a7746228d0c4b798f9ce1f else 0) else (if j = 763 then 0x80001aae7e2fa73945568521a45a8da619b else 0)) else (if j < 765 then (if j = 764 then 0x80003cdebd006668d96f80e4845a82a4d8e else 0) else (if j < 768 then (if j = 765 then 0x8007eceacc00672859727c24a4ce779e9a6 else 0) else (if j = 768 then 0x8000181e305fe709f55f8c1ee4b27ea61a4 else 0)))) else (if j < 773 then (if j < 772 then (if j = 771 then 0x80001679f77a2799a9a28ddc155e78a29b2 else 0) else (if j = 772 then 0x80001916743da659bd8285e034b28ba6d99 else 0)) else (if j < 774 then (if j = 773 then 0x800017fe575aa47a2d728b5f84d272a759b else 0) else (if j < 775 then (if j = 774 then 0x8000165a1e77a6aa4179901d45226ba51a8 else 0) else (if j = 775 then 0x8000185225606709159388de451283a15b2 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 105 oHint uHint (105+k)) 672 6 := by
  decide +kernel


theorem checked : Rows 105 106 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row105

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
