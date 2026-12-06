import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row316

private def oHint (j : Nat) : Nat := (if j < 374 then (if j < 356 then (if j < 353 then (if j < 352 then (if j = 351 then 0xc2a68bcd7382c9affcfbb214c7acd4edd86 else 0) else (if j = 352 then 0xb3e47a3d9a884ddffcdca25667ed26d3dab else 0)) else (if j < 354 then (if j = 353 then 0xc428fbf1637c4d9ffcdcb4950780c8f217c else 0) else (if j < 355 then (if j = 354 then 0xbee76b497c818ddffcd2af1557b8e4ec578 else 0) else (if j = 355 then 0xbea85b65747d922ffc9cae956794f6e9578 else 0)))) else (if j < 359 then (if j < 357 then (if j = 356 then 0xc3a97bcd677b4f2ffcc9ba146788d9ecd6f else 0) else (if j < 358 then (if j = 357 then 0xc1299bb9737a90effca9b45357b50ae8967 else 0) else (if j = 358 then 0xc0696ba57b7a0e6ffcd1b09387e4eaf016c else 0))) else (if j < 372 then (if j = 359 then 0xc52bfc2d4374d17fa8e0b995d768b8ffd36 else 0) else (if j < 373 then (if j = 372 then 0xc86c9c3d3f74501ffce3c5940768bff2950 else 0) else (if j = 373 then 0xc6acdc414273926ffcbcc1d48738eef312d else 0))))) else (if j < 450 then (if j < 441 then (if j < 375 then (if j = 374 then 0xc5acdc415372cf1ffce5bb9327c0cefad40 else 0) else (if j = 375 then 0xc4abcbf15e764f3ffcddc2d227bcf9e7156 else 0)) else (if j < 442 then (if j = 441 then 0xc5eb9c255076916ffcbabbd4976cd9fb92b else 0) else (if j < 449 then (if j = 442 then 0xc6ac9c8d587351effc9cb85337750bff10b else 0) else (if j = 449 then 0xc4eecc1d326fd26ffce3cf93573d26e2d0e else 0)))) else (if j < 453 then (if j < 451 then (if j = 450 then 0xc56c7c295775101ffcccc05287a501f3124 else 0) else (if j < 452 then (if j = 451 then 0xc82f7cb12c6d52cffccac814371d05fb4e5 else 0) else (if j = 452 then 0xc72d1c193a73d0cffce7cbd39768deebd38 else 0))) else (if j < 454 then (if j = 453 then 0xc66f5c39296e91affcf7cb53a778e2ed529 else 0) else (if j < 455 then (if j = 454 then 0xc4ee0c3d4f728fcffcdec59127c522ea91e else 0) else (if j = 455 then 0xc5f08cad316b913ffce6cdd277553bf34c4 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 482 then (if j < 440 then (if j < 404 then (if j < 400 then (if j < 399 then (if j = 398 then 0x803ddffd625ed60881acf19a55d72b78805 else 0) else (if j = 399 then 0x803e0ffdcd3d59e8b57ef11915fb336fc2c else 0)) else (if j < 401 then (if j = 400 then 0x803ddffdd0391e585d5bf0d985f32e7042c else 0) else (if j < 403 then (if j = 401 then 0x803daffdfd255ce92d60ea59263b386d838 else 0) else (if j = 403 then 0x800018ce5846b407bd259725b52e47c70a5 else 0)))) else (if j < 407 then (if j < 406 then (if j = 404 then 0x800019a2814b728754e59b66b4d260c408c else 0) else (if j = 406 then 0x80001a2a8c5a6ce70ce99be6e4f26ab88a1 else 0)) else (if j < 409 then (if j = 407 then 0x80001946635770a7690597e6051653bfcb1 else 0) else (if j < 410 then (if j = 409 then 0x800019a2584aafa7e11c9b25952a4ebfcac else 0) else (if j = 410 then 0x80001a52864f6e8780d99f2664d65cbd0a1 else 0))))) else (if j < 461 then (if j < 447 then (if j < 443 then (if j = 440 then 0x803783156aac944bfadc53e497c686fc001 else 0) else (if j = 443 then 0x8037d6bfff5f5c142e0678bad59a478a8a0 else 0)) else (if j < 459 then (if j = 447 then 0x80389697ff5d1a251a00773b659a4d840b0 else 0) else (if j < 460 then (if j = 459 then 0x800017a66363adc49a2b70e7357b4883514 else 0) else (if j = 460 then 0x8000166e4762add54e6a6ce685ab5a87cfe else 0)))) else (if j < 479 then (if j < 477 then (if j = 461 then 0x800017aa3265ee54de37712635835a85107 else 0) else (if j < 478 then (if j = 477 then 0x803d5ffd555316290dc5e95ae6231f78c12 else 0) else (if j = 478 then 0x803d2ffd754b598861b8ee1a660f2a7640e else 0))) else (if j < 480 then (if j = 479 then 0x803c1fc97353d4d951b4e71af62f3878401 else 0) else (if j < 481 then (if j = 480 then 0x803cfffd7a495b791171e9daf60b2e7740d else 0) else (if j = 481 then 0x803b8f8d276914f859f4e71ba62b1c7dc01 else 0)))))) else (if j < 690 then (if j < 569 then (if j < 484 then (if j < 483 then (if j = 482 then 0x803bdfd91a59d868c5dbe3dc16471d7d001 else 0) else (if j = 483 then 0x803c8ffdbe2e9a4909ade859f65f3f71417 else 0)) else (if j < 486 then (if j = 484 then 0x803c1ffd6547559975d3e2db466b3278006 else 0) else (if j < 506 then (if j = 486 then 0x803b6fb52c6411790607e21bc667207d401 else 0) else (if j = 506 then 0x8036763bff669af3e62f797905c64f90491 else 0)))) else (if j < 631 then (if j < 577 then (if j = 569 then 0x800017966399d47a816573e8d8fd91d5486 else 0) else (if j < 582 then (if j = 577 then 0x80001b798e56aa862610b299260ad76ed85 else 0) else (if j = 582 then 0x80001bb5705de4d5ee6ab419b5feda72167 else 0))) else (if j < 635 then (if j = 631 then 0x803639896679df8c3940635e187a3bffc35 else 0) else (if j < 688 then (if j = 635 then 0x800013dfb841a925f636a05d36835e2f1f0 else 0) else (if j = 688 then 0x8000156b8452e815b1e7a09d066b43345fb else 0))))) else (if j < 696 then (if j < 693 then (if j < 692 then (if j = 690 then 0x80001327128424d6d2119a1cc71342385db else 0) else (if j = 692 then 0x8000149ee18621174df899dcc72f1a3fde1 else 0)) else (if j < 694 then (if j = 693 then 0x8000158b0a6924d6c1f09d9cf6cb263b1f0 else 0) else (if j < 695 then (if j = 694 then 0x80001582d57b66c5e1fb9e1ba6c73c399f2 else 0) else (if j = 695 then 0x800015ae4aa2230695ee9a9b373b1e419e6 else 0)))) else (if j < 699 then (if j < 697 then (if j = 696 then 0x800013a32677a6960a279cdbc6df4c365ee else 0) else (if j < 698 then (if j = 697 then 0x8000155335546466c62a9d1ca6db1034229 else 0) else (if j = 698 then 0x800016df2943e6f64e0ea09c869b2636e0b else 0))) else (if j < 701 then (if j = 699 then 0x8000157e7680e5b65a379cdb270f33389fc else 0) else (if j < 702 then (if j = 701 then 0x80001805e189272546389fda16eb2f34e1e else 0) else (if j = 702 then 0x800015ba369e63d5ce329c1a27332a3aa04 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 0 16 := by
  exact cached_segment 316 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 16 16 := by
  exact cached_segment 316 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 32 16 := by
  exact cached_segment 316 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 48 16 := by
  exact cached_segment 316 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 64 16 := by
  exact cached_segment 316 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 80 16 := by
  exact cached_segment 316 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 96 16 := by
  exact cached_segment 316 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 112 16 := by
  exact cached_segment 316 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 128 16 := by
  exact cached_segment 316 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 144 16 := by
  exact cached_segment 316 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 160 16 := by
  exact cached_segment 316 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 176 16 := by
  exact cached_segment 316 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 192 16 := by
  exact cached_segment 316 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 208 16 := by
  exact cached_segment 316 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 224 16 := by
  exact cached_segment 316 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 240 16 := by
  exact cached_segment 316 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 256 16 := by
  exact cached_segment 316 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 272 16 := by
  exact cached_segment 316 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 288 16 := by
  exact cached_segment 316 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 304 16 := by
  exact cached_segment 316 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 320 16 := by
  exact cached_segment 316 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 336 16 := by
  exact cached_segment 316 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 352 16 := by
  exact cached_segment 316 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 368 16 := by
  exact cached_segment 316 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 384 16 := by
  exact cached_segment 316 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 400 16 := by
  exact cached_segment 316 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 416 16 := by
  exact cached_segment 316 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 432 16 := by
  exact cached_segment 316 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 448 16 := by
  exact cached_segment 316 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 316 oHint uHint (316+k)) 464 3 := by
  exact cached_segment 316 oHint uHint 464 3 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 316 317 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row316

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
