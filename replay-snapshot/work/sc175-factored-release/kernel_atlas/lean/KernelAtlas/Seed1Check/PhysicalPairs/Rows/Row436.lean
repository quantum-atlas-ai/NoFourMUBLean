import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row436

private def oHint (j : Nat) : Nat := (if j < 681 then (if j < 675 then (if j < 673 then (if j = 672 then 0x9ff53625d89d15345fbb9414cffcf10ef28 else 0) else (if j < 674 then (if j = 673 then 0xa0b36605f19e9893f38d8fd17ffce823f23 else 0) else (if j = 674 then 0x9cf525f9e6a715e4039e8f138ffcfa1b318 else 0))) else (if j < 676 then (if j = 675 then 0x9c3305a9d0a9d73483878ad3affcf71ff16 else 0) else (if j < 677 then (if j = 676 then 0x9c758569dfab5384d7a48a952ffd060eb36 else 0) else (if j = 677 then 0x9f750559f2ab55a463908a91cffcfa1c741 else 0)))) else (if j < 685 then (if j < 682 then (if j = 681 then 0x9c7264a5d3be57949f6481903ffd032e730 else 0) else (if j < 683 then (if j = 682 then 0x99b2f4e9d0b81634f77081937ffd0c21325 else 0) else (if j = 683 then 0x9a7444b5e3bcd514c77380923ffd1221b36 else 0))) else (if j < 687 then (if j < 686 then (if j = 685 then 0x9cf26421c0c5d65543617d50fffd102534d else 0) else (if j = 686 then 0x997093d9abd198253347770f8ffd1b36b2e else 0)) else (if j < 715 then (if j = 687 then 0x97f2b459c5c5d5c54b597852cffd2224336 else 0) else (if j = 715 then 0x9df083517ee557455b43724caffd2634b6b else 0)))))

private def uHint (j : Nat) : Nat := (if j < 618 then (if j < 489 then (if j < 470 then (if j < 467 then (if j < 466 then (if j = 452 then 0x803e7ff13857ab84b985ffdc851da16f59c else 0) else (if j = 466 then 0x80001959f950ee6312b48d167ce153416c1 else 0)) else (if j < 468 then (if j = 467 then 0x80001969c9516d941aa98f970cb949432bd else 0) else (if j < 469 then (if j = 468 then 0x80001995b9612c14527a8f16ccad484a2ab else 0) else (if j = 469 then 0x80001959e76228c482808f970c795549aa8 else 0)))) else (if j < 476 then (if j < 473 then (if j = 470 then 0x800018821b4dea647abe8c977c856140ebf else 0) else (if j = 473 then 0x80001875eb52ec54d6a78b977c955943ebc else 0)) else (if j < 487 then (if j = 476 then 0x80001875e865a824b6ab8e173c495e4a6ac else 0) else (if j < 488 then (if j = 487 then 0x800019397991a38721f367a0187e4b75224 else 0) else (if j = 488 then 0x800019add77be1c6f9f4722058063d77e19 else 0))))) else (if j < 499 then (if j < 493 then (if j < 491 then (if j = 489 then 0x80001a59787b23d7a1e06c9fc8922f77226 else 0) else (if j = 491 then 0x800019cd697ca7d75dde6ade18ea4075228 else 0)) else (if j < 494 then (if j = 493 then 0x80001989bd6b6287ce16711ec84a277b22c else 0) else (if j < 495 then (if j = 494 then 0x8000194d3e81a7871229675de8f23f74a3b else 0) else (if j = 495 then 0x8000184d7287a7172a20675db8ca4f75e32 else 0)))) else (if j < 577 then (if j < 537 then (if j = 499 then 0x8000189d3e8025f82a2f655d58fa3279243 else 0) else (if j < 576 then (if j = 537 then 0x80001b6a089aceb426be92226bd0de3dac6 else 0) else (if j = 576 then 0x803ff511c77f4f1c6eeb4e33187a4f81125 else 0))) else (if j < 603 then (if j = 577 then 0x803ff5c99b6e4a5d73374a3258a2478991d else 0) else (if j < 605 then (if j = 603 then 0x800017f60e4fe3f77a9b5322b7f60f77e99 else 0) else (if j = 605 then 0x8000184a135be626427a56a3a79a2a74e87 else 0)))))) else (if j < 629 then (if j < 623 then (if j < 620 then (if j < 619 then (if j = 618 then 0x803ffbd8488c9f9d49448f34f6d2d91c97e else 0) else (if j = 619 then 0x8033c88a32d51416f5727c554ffd2255e39 else 0)) else (if j < 621 then (if j = 620 then 0x803487fa33dc10d7c1767c54fffd2856638 else 0) else (if j < 622 then (if j = 621 then 0x8034787227d85427914c7c94bffd2555e40 else 0) else (if j = 622 then 0x803387a1f0d91568c54d7e14cffd2a5463c else 0)))) else (if j < 626 then (if j < 624 then (if j = 623 then 0x8033781dffd2964765867e554ffd1f57231 else 0) else (if j < 625 then (if j = 624 then 0x803397be06dc5078f5657b158ffd3652a38 else 0) else (if j = 625 then 0x8033774dcad853d939847e155ffd2d5562c else 0))) else (if j < 627 then (if j = 626 then 0x8034a7e1f7da1238a16f7cd4effd2a56638 else 0) else (if j < 628 then (if j = 627 then 0x803457adf4e050899d3f7b54fffd3752e3f else 0) else (if j = 628 then 0x8033b80dbed4967881767e157ffd275562e else 0))))) else (if j < 668 then (if j < 647 then (if j < 632 then (if j = 629 then 0x80337735c3de922a21577c555ffd3a51e36 else 0) else (if j = 632 then 0x8035b78592e5d08a79597d150ffd3358e24 else 0)) else (if j < 658 then (if j = 647 then 0x803ff51d827e4d7d4b134df168f6507e92a else 0) else (if j < 667 then (if j = 658 then 0x803ff5511581846d73eb507266f292950f4 else 0) else (if j = 667 then 0x800019e18f7d57198a32a99639b12c82653 else 0)))) else (if j < 766 then (if j < 670 then (if j = 668 then 0x800018e17d841a1a3a0ea49509e92688a58 else 0) else (if j < 762 then (if j = 670 then 0x80001a016f91d5d79a87af582855438f22f else 0) else (if j = 762 then 0x803ff3b2b79360a76e2e942e74b97c79242 else 0))) else (if j < 767 then (if j = 766 then 0x803617439d68d4fa21197cfff62df34a56a else 0) else (if j < 779 then (if j = 767 then 0x8036a7c39172592920da7afff669e24cd6a else 0) else (if j = 779 then 0x8036774bac75552a40ca7a3ff62df84a96f else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 436 oHint uHint (436+k)) 336 11 := by
  decide +kernel


theorem checked : Rows 436 437 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row436

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
