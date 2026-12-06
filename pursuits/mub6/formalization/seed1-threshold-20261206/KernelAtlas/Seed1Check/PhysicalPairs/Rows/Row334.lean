import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row334

private def oHint (j : Nat) : Nat := (if j < 473 then (if j < 466 then (if j < 387 then (if j < 385 then (if j = 384 then 0x40b664200c93deafcad16087cffd758de64 else 0) else (if j < 386 then (if j = 385 then 0x40f5b48425951d5faab75a072ffd8f8da6f else 0) else (if j = 386 then 0x3a74d3a4598bdcfffed367057fcd808e66e else 0))) else (if j < 420 then (if j < 388 then (if j = 387 then 0x3c74846450919c8fb6ac62063ffd7d90e61 else 0) else (if j = 388 then 0x39f68420018edf8fcae16446ffdd688b282 else 0)) else (if j < 421 then (if j = 420 then 0x78f3398b0f33d8f83619ac24d38cc856bff else 0) else (if j = 421 then 0x7eb259171f359617ea619be663f4db557ff else 0)))) else (if j < 469 then (if j < 467 then (if j = 466 then 0x3bb2840855965c2f8abd6406effda884a54 else 0) else (if j < 468 then (if j = 467 then 0x383494180c94deef7adf6146fffd927ee8d else 0) else (if j = 468 then 0x3bb3c4a00e985eff06c86308dffd7a83e6c else 0))) else (if j < 471 then (if j < 470 then (if j = 469 then 0x397304844295dd0f36b95fc6cffd998367c else 0) else (if j = 470 then 0x337283746d8d5beff6d967440ffdad81a7e else 0)) else (if j < 472 then (if j = 471 then 0x3470f3b08d8f9b2fcab76b048ffda587258 else 0) else (if j = 472 then 0x3435845c118f9f3f62df61c60ffd68866a7 else 0))))) else (if j < 660 then (if j < 476 then (if j < 474 then (if j = 473 then 0x3473a35832911e6fc6ed6d865ffd7882672 else 0) else (if j < 475 then (if j = 474 then 0x33f2842c55919d7f2ac969c65ffd6b8767a else 0) else (if j = 475 then 0x2fb122fc778d9d3f92ef70c4bffd818127b else 0))) else (if j < 657 then (if j < 653 then (if j = 476 then 0x337143dc4896ddced6e56886dffd8c79a8e else 0) else (if j = 653 then 0x77098cdd4f6f401f41e0cb526638b6e69da else 0)) else (if j < 659 then (if j = 657 then 0x840aeca16775001fa5a8c154e574afebdfb else 0) else (if j = 659 then 0x86ba1120d6935e9b9fcf135a1ffd84a2dff else 0)))) else (if j < 663 then (if j < 661 then (if j = 660 then 0x827b10c8df96dd2b3ffb1397fffd6f9c252 else 0) else (if j < 662 then (if j = 661 then 0x827b309cdd951eab77ea169a1ffd559d639 else 0) else (if j = 662 then 0x86b961f0d48e5dbb43d50edb5ffd8a9e20a else 0))) else (if j < 668 then (if j < 664 then (if j = 663 then 0x8bfb912ccf8b603c1bba0d5a9ffd64b31f1 else 0) else (if j = 664 then 0x843a319cd1915cab27fa0f1a1ffd7d99e3c else 0)) else (if j < 669 then (if j = 668 then 0x7c393091159d5e1ad7c41e17fffd8197e27 else 0) else (if j = 669 then 0x82bb20c0f8919fbb7bc2165aaffd4fa461c else 0))))))

private def uHint (j : Nat) : Nat := (if j < 560 then (if j < 539 then (if j < 363 then (if j < 360 then (if j < 345 then (if j = 342 then 0x803ff8265549e03c59549693f80d138eb1c else 0) else (if j = 345 then 0x803ff756dd605bdc04fe98546749258db2c else 0)) else (if j < 361 then (if j = 360 then 0x80001642ba9552ca5d95622709514fad9aa else 0) else (if j < 362 then (if j = 361 then 0x800017267f93123a05c15fa6694d57af1b3 else 0) else (if j = 362 then 0x80001636799ad66a319463a6196d41b0dae else 0)))) else (if j < 368 then (if j < 366 then (if j = 363 then 0x80001512af9916bac18465e6a95d3fb0da1 else 0) else (if j = 366 then 0x8000168e8f91147ac58864e5f95143b31a7 else 0)) else (if j < 537 then (if j = 368 then 0x800015d27e93559a61c862a6993d50b15a5 else 0) else (if j < 538 then (if j = 537 then 0x803ffbe639579244f3133bac17cd55d11c7 else 0) else (if j = 538 then 0x803ffa8a074adac4ff413febc80d35d65b9 else 0))))) else (if j < 555 then (if j < 541 then (if j < 540 then (if j = 539 then 0x803ffafdcb681a147319432c37a523d51d5 else 0) else (if j = 540 then 0x803ffb623061987412e940ea577940d91d9 else 0)) else (if j < 542 then (if j = 541 then 0x803ff9d994595d05a35944eca80925d59aa else 0) else (if j < 554 then (if j = 542 then 0x803ff971f85ca044731943aa87ed10da9d9 else 0) else (if j = 554 then 0x803ffa826849d6858f0739ab182954d1dc7 else 0)))) else (if j < 557 then (if j < 556 then (if j = 555 then 0x803ffade735c1684f2c43ba9b7c158d49de else 0) else (if j = 556 then 0x803ff8b20c475fb5b7433fab78791ad51c4 else 0)) else (if j < 558 then (if j = 557 then 0x803ffa2a274bda25ab1341a9e7d15adb5a4 else 0) else (if j < 559 then (if j = 558 then 0x803ff9a22a601df4cedd42e937b532db9d8 else 0) else (if j = 559 then 0x803ff83e014fa0b61f1f4529a81d35db9ad else 0)))))) else (if j < 757 then (if j < 752 then (if j < 630 then (if j < 561 then (if j = 560 then 0x803ff8e26a44dbf64afa3c29e86d49d31c6 else 0) else (if j = 561 then 0x803ff9d5fd565906231d3f2bf82944d0db8 else 0)) else (if j < 631 then (if j = 630 then 0x8000168ddf60b235767d4ce4758f1a9a1a0 else 0) else (if j < 632 then (if j = 631 then 0x8000184dcc363837b1dc4a64b597219dd8f else 0) else (if j = 632 then 0x80001409f4702c17f6894da505b73095d85 else 0)))) else (if j < 754 then (if j < 753 then (if j = 752 then 0x800014e60b88a56d0d03515cb90231cfd40 else 0) else (if j = 753 then 0x800015421789e53d9cbb4ddca90a2bd3148 else 0)) else (if j < 755 then (if j = 754 then 0x8000142e3886630dfcf9505cf9021ed4942 else 0) else (if j < 756 then (if j = 755 then 0x800014d22b82a39dc4f14edcb90a26d6d39 else 0) else (if j = 756 then 0x800014563f7c631dd518521d48e622d2940 else 0))))) else (if j < 767 then (if j < 761 then (if j < 760 then (if j = 757 then 0x800015862e90e27c28ff541e490e2bc4d4e else 0) else (if j = 760 then 0x8000145a3676a4ef5cba4a9bd8fa1de0d3d else 0)) else (if j < 762 then (if j = 761 then 0x80001562448762bdc4ae4e5d98fa1ed0952 else 0) else (if j < 766 then (if j = 762 then 0x80001472487a213f1cde4ddc6915fcdd550 else 0) else (if j = 766 then 0x800017b54c772116e7225ed9896a33b7d7d else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x80001755698063a65af35fd9b9563bb3d84 else 0) else (if j = 778 then 0x800017c13674619603735c98598231bb187 else 0)) else (if j < 781 then (if j = 780 then 0x8000177d45852305773c5dd8599638b518e else 0) else (if j < 782 then (if j = 781 then 0x8000187d31835ef65b1e609879b23fb0188 else 0) else (if j = 782 then 0x800018553e8fe0a5d2f0619869ce43ab190 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 0 16 := by
  exact cached_segment 334 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 16 16 := by
  exact cached_segment 334 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 32 16 := by
  exact cached_segment 334 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 48 16 := by
  exact cached_segment 334 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 64 16 := by
  exact cached_segment 334 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 80 16 := by
  exact cached_segment 334 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 96 16 := by
  exact cached_segment 334 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 112 16 := by
  exact cached_segment 334 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 128 16 := by
  exact cached_segment 334 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 144 16 := by
  exact cached_segment 334 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 160 16 := by
  exact cached_segment 334 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 176 16 := by
  exact cached_segment 334 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 192 16 := by
  exact cached_segment 334 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 208 16 := by
  exact cached_segment 334 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 224 16 := by
  exact cached_segment 334 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 240 16 := by
  exact cached_segment 334 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 256 16 := by
  exact cached_segment 334 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 272 16 := by
  exact cached_segment 334 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 288 16 := by
  exact cached_segment 334 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 304 16 := by
  exact cached_segment 334 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 320 16 := by
  exact cached_segment 334 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 336 16 := by
  exact cached_segment 334 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 352 16 := by
  exact cached_segment 334 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 368 16 := by
  exact cached_segment 334 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 384 16 := by
  exact cached_segment 334 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 400 16 := by
  exact cached_segment 334 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 416 16 := by
  exact cached_segment 334 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 432 16 := by
  exact cached_segment 334 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 334 oHint uHint (334+k)) 448 1 := by
  exact cached_segment 334 oHint uHint 448 1 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 334 335 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row334

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
