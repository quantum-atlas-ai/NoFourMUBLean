import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row494

private def oHint (j : Nat) : Nat := (if j = 575 then 0xaca628c1e875bc20065a7a95d6b3444ae91 else 0)

private def uHint (j : Nat) : Nat := (if j < 632 then (if j < 567 then (if j < 562 then (if j < 544 then (if j < 531 then (if j = 519 then 0x803ff71e09a5501b05d89c11d8534a42e09 else 0) else (if j = 531 then 0x800017f6c094566a70f1882669d5359896e else 0)) else (if j < 551 then (if j = 544 then 0x8000187a32949aaa1d2d882629654199582 else 0) else (if j = 551 then 0x80001afe738b8ee985528268d9713b9517e else 0))) else (if j < 564 then (if j < 563 then (if j = 562 then 0x80001931b559a2090a378cd636ea2891e3f else 0) else (if j = 563 then 0x8000184d746265199a3a899746f21a93e3c else 0)) else (if j < 565 then (if j = 564 then 0x80001849c64fa569b62889d5f6d64092e36 else 0) else (if j < 566 then (if j = 565 then 0x8000184de36025895ddb8b56f6724d92a2e else 0) else (if j = 566 then 0x80001755f25b255a25ef8756d68e479622f else 0))))) else (if j < 572 then (if j < 569 then (if j < 568 then (if j = 567 then 0x80001926165e203925dc8e5646764793a31 else 0) else (if j = 568 then 0x800017e62f64e46975a28a9726226194228 else 0)) else (if j < 570 then (if j = 569 then 0x8000186ddd63a1b97a028a9706a63095238 else 0) else (if j < 571 then (if j = 570 then 0x800018259067a718ca278897a6ce338ea3e else 0) else (if j = 571 then 0x800017edae71254921f8891836962e92638 else 0)))) else (if j < 574 then (if j < 573 then (if j = 572 then 0x8000189d7f656358e2588917471a1090e4c else 0) else (if j = 573 then 0x800018c5c96ea41875ef8c97b686388fa3a else 0)) else (if j < 630 then (if j = 574 then 0x8000187a095fa3c8d9e98997266e4e92634 else 0) else (if j < 631 then (if j = 630 then 0x800016b25d849406571c6a6ea8d52d6ea4b else 0) else (if j = 631 then 0x80001866596299782a6f71ae688d386e63a else 0)))))) else (if j < 722 then (if j < 663 then (if j < 656 then (if j < 655 then (if j = 632 then 0x80001396729f87aa9f0b696eb8f1077724e else 0) else (if j = 655 then 0x800476ea1e96001f9ddf8a23787d7295dc2 else 0)) else (if j < 657 then (if j = 656 then 0x80039646179e801fa1ea882348918695db4 else 0) else (if j < 662 then (if j = 657 then 0x800896e9ff9e801fa5d9896268618c941c9 else 0) else (if j = 662 then 0x80377775a5ee90d58a525aa1bffd45639ab else 0)))) else (if j < 666 then (if j < 665 then (if j = 663 then 0x8037b62dadea9095bea45ea12ffd566099d else 0) else (if j = 665 then 0x803797bdbfecd325a9ff59e27ffd33629b8 else 0)) else (if j < 669 then (if j = 666 then 0x8037472dd7ec4ea5da4a5e60effd48631a8 else 0) else (if j < 710 then (if j = 669 then 0x8037d64599ec1444f2a55b620ffd4f6199d else 0) else (if j = 710 then 0x803ff241d9a69b05e7d6cb16c92e1d98c9e else 0))))) else (if j < 736 then (if j < 730 then (if j < 727 then (if j = 722 then 0x80001ace6c35e3a56a79b05df4e64e5fe5d else 0) else (if j = 727 then 0x80001af6912c65756a52af5d94f25a61e50 else 0)) else (if j < 731 then (if j = 730 then 0x80030d32f3006714922fb91d24da5361a41 else 0) else (if j < 733 then (if j = 731 then 0x80062caed1006575de38b09d657e4763a38 else 0) else (if j = 733 then 0x80001a6e9831a3059e71b15e6502425fe57 else 0)))) else (if j < 741 then (if j < 740 then (if j = 736 then 0x80001c9ee8082554d64bbc9db4d6465ea44 else 0) else (if j = 740 then 0x80001a52b82fa405d643b11e95463f6223e else 0)) else (if j < 742 then (if j = 741 then 0x80363e718f77d944464fffdb56f19f63d63 else 0) else (if j < 743 then (if j = 742 then 0x80366e7565661934de9cffdc56f9906495d else 0) else (if j = 743 then 0x80370e55a07f1834d216ffdbd6d5a56016b else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 494 oHint uHint (494+k)) 288 1 := by
  decide +kernel


theorem checked : Rows 494 495 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row494

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
