import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row495

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 655 then (if j < 565 then (if j < 551 then (if j < 531 then (if j = 519 then 0x803ff771f49dce9b75f28f95383f2548618 else 0) else (if j < 544 then (if j = 531 then 0x80001816d19394fa84ee756b6a5d3395556 else 0) else (if j = 544 then 0x8000188e4392d98a352b7a2a29bd3e95d73 else 0))) else (if j < 563 then (if j < 562 then (if j = 551 then 0x80001b1a8b8a8d39914f6feda9d93b91d6c else 0) else (if j = 562 then 0x800018f9b55ca2990e318059b73a218fa34 else 0)) else (if j < 564 then (if j = 563 then 0x80001811756525c99e317cdaa7421791e30 else 0) else (if j = 564 then 0x80001805c652a619be1f7d99571a3a9122b else 0)))) else (if j < 572 then (if j < 568 then (if j < 566 then (if j = 565 then 0x8000180de362a63969d47eda56ba4591624 else 0) else (if j = 566 then 0x80001711f35de61a2de77ada36d64094e24 else 0)) else (if j < 570 then (if j = 568 then 0x800017a22f672519819d7e5a866a5593220 else 0) else (if j = 570 then 0x800017e5916a67b8d61f7cdac7162e8d234 else 0))) else (if j < 631 then (if j < 630 then (if j = 572 then 0x80001861816823e8e6507cda876a0d8ea40 else 0) else (if j = 630 then 0x80001682648753963f2459efe94d2e6e65b else 0)) else (if j < 632 then (if j = 631 then 0x800018465e6459481275626f7905386e249 else 0) else (if j = 632 then 0x8000136e7ca286fa8711587029650876a5e else 0))))) else (if j < 664 then (if j < 659 then (if j < 656 then (if j = 655 then 0x800546d22899401f45e475a7592986925a4 else 0) else (if j < 657 then (if j = 656 then 0x8004d63221a1801f49f073e729399992d95 else 0) else (if j = 657 then 0x800936d208a1001f59de7725e8fd9c911ae else 0))) else (if j < 662 then (if j < 661 then (if j = 659 then 0x8036b6499fe4d4c6126b53e42ffd745bd8e else 0) else (if j = 661 then 0x8036a60186e65825568952649ffd755c987 else 0)) else (if j < 663 then (if j = 662 then 0x8037078d9eead215864f5023bffd7261591 else 0) else (if j = 663 then 0x80375655a4e751d5ba9d54a31ffd815e982 else 0)))) else (if j < 668 then (if j < 666 then (if j < 665 then (if j = 664 then 0x8036371da1e815056a4c50e3fffd726058e else 0) else (if j = 665 then 0x803717d1b6e914459e044ee48ffd626099d else 0)) else (if j < 667 then (if j = 666 then 0x8036d749cce8d005ce4953a30ffd7560d8d else 0) else (if j = 667 then 0x8036678dcfe913d5421b51a39ffd6c62590 else 0))) else (if j < 710 then (if j < 669 then (if j = 668 then 0x8036f67dc0e4d615ce3953a46ffd685cd93 else 0) else (if j = 669 then 0x8037967192e8d534fa9d5223cffd7a5f984 else 0)) else (if j < 743 then (if j = 710 then 0x803ff269caa61955dbfac319999a1999478 else 0) else (if j = 743 then 0x8036fe919e7d97b4d219ffde76f1985c955 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 495 oHint uHint (495+k)) 272 16 := by
  decide +kernel


theorem checked : Rows 495 496 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row495

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
