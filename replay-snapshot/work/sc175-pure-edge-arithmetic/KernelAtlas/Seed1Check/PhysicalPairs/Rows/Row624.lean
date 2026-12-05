import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row624

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 665 then (if j < 643 then (if j < 639 then (if j < 636 then (if j < 634 then (if j = 633 then 0x803ffabd9258acb60a174d9dac9de49cd66 else 0) else (if j = 634 then 0x803ffb6dc050ec64923f4e5c9cc20999953 else 0)) else (if j < 637 then (if j = 636 then 0x8000159d6d94a9d856294919b9e9d39c682 else 0) else (if j = 637 then 0x8000162142a2a518e22a4698da05e39f673 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x8000154d7c85ed48fe07489a29edd09ba83 else 0) else (if j = 640 then 0x800016615595e449e604481939e9ec9ee66 else 0)) else (if j < 642 then (if j = 641 then 0x800014c1029f2899866a3f57da51dca4a82 else 0) else (if j = 642 then 0x800015cd239be528da7744d889f1e1a1a7f else 0)))) else (if j < 661 then (if j < 659 then (if j < 644 then (if j = 643 then 0x80001590d7aa62d9c2843e572a49eda6a77 else 0) else (if j = 644 then 0x8000166900a75fa912924417f9f1efa3a73 else 0)) else (if j < 660 then (if j = 659 then 0x80001865da7b5a986a5d68e3d8bd619e215 else 0) else (if j = 660 then 0x8000187216712017b21e6d6438f16a9e5e5 else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x8000180de57f5f971e5c6ae308f9849e9e7 else 0) else (if j = 662 then 0x8000195dc9879897d6446d63d8b57395e12 else 0)) else (if j < 664 then (if j = 663 then 0x80001839db80d5d836ac66e3b8556a9e230 else 0) else (if j = 664 then 0x8000191de67c9cc78e316ea3d8d97299df5 else 0))))) else (if j < 707 then (if j < 669 then (if j < 667 then (if j < 666 then (if j = 665 then 0x8000196e008e5d572dca70e4493d838f5e4 else 0) else (if j = 666 then 0x800018da158656b7b2456d24f89d729520b else 0)) else (if j < 668 then (if j = 667 then 0x8000193a30829d96b9f0732498f987919da else 0) else (if j = 668 then 0x8000181e28855f4739f96da4292d88951de else 0))) else (if j < 691 then (if j < 689 then (if j = 669 then 0x80001815e98ddb3696846a2308bd98991f9 else 0) else (if j = 689 then 0x803ffc5d3b66ec55320c459ddc95fd99975 else 0)) else (if j < 697 then (if j = 691 then 0x803ffbada05ee8849e514d1e6c56069b951 else 0) else (if j = 697 then 0x803ffd112a4d6935966b495f5cb9f794563 else 0)))) else (if j < 764 then (if j < 709 then (if j < 708 then (if j = 707 then 0x800014cd51a2e7985a6446982a2dd3a0e81 else 0) else (if j = 708 then 0x8000159106b11d8982a342d66a45f2a5e6f else 0)) else (if j < 763 then (if j = 709 then 0x80001404eaac25293ec73e565a75dca8e84 else 0) else (if j = 763 then 0x80001f162c06239711f69a5db521de94248 else 0))) else (if j < 766 then (if j < 765 then (if j = 764 then 0x800adeda440062472615945ee5f1d090a34 else 0) else (if j = 765 then 0x800dbeba4b0064d6b608919e9679d68ea26 else 0)) else (if j < 769 then (if j = 766 then 0x800019913640e3da92819a58c4823491e75 else 0) else (if j < 772 then (if j = 769 then 0x80001e4e14139ef7ca27985e44c9db94a5a else 0) else (if j = 772 then 0x80001d661e126217c22c985ce549f39064c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 624 oHint uHint (624+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 624 oHint uHint (624+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 624 oHint uHint (624+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 624 oHint uHint (624+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 624 oHint uHint (624+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 624 oHint uHint (624+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 624 oHint uHint (624+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 624 oHint uHint (624+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 624 oHint uHint (624+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 624 oHint uHint (624+k)) 144 15 := by
  decide +kernel


theorem checked : Rows 624 625 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row624

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
