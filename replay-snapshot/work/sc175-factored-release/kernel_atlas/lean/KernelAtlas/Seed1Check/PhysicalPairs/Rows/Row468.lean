import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row468

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x667219fc9758a57ffd3dd7dd3830d9aed2c else 0) else (if j = 609 then 0x63b05a24776163dffd4bd75d67e106a6d33 else 0)) else (if j < 611 then (if j = 610 then 0x66f2ca50bc5c22dffd1edcdbc850c2b791a else 0) else (if j < 612 then (if j = 611 then 0x64b1fa40a65ee2bffd31dbdb780cebb291f else 0) else (if j = 612 then 0x62334ac0865c647ffd1edb9b97e8dbbb513 else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x63340b6cb760e13ffce1e15b97e8aec1510 else 0) else (if j < 615 then (if j = 614 then 0x6132fb3cba671f9ffcebe31a67b8d6bcd13 else 0) else (if j = 615 then 0x62b22aacd268dfaffcefe31b07f4dab2122 else 0))) else (if j < 617 then (if j = 616 then 0x6171ca88a063e39ffd02dddcc7bce6ab537 else 0) else (if j < 618 then (if j = 617 then 0x61319a2c9d61629ffd36e11cc818e8a7d21 else 0) else (if j = 618 then 0x52375cb4aa77979ffcdbfddb87408ec70d2 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 743 then (if j < 710 then (if j < 551 then (if j = 519 then 0x80001afa469b56932e5c9e5f6a255a64625 else 0) else (if j < 672 then (if j = 551 then 0x80363ffd2c80d5d52628d0dfc891e14bd91 else 0) else (if j = 672 then 0x803ff5560ab9139a0a0bc05c16a2d06e50e else 0))) else (if j < 741 then (if j = 710 then 0x803ff60edfa8485616f5876d543ecc611a8 else 0) else (if j < 742 then (if j = 741 then 0x8000195153a0daf74e52981bba3d819a967 else 0) else (if j = 742 then 0x8000198134965a57868b991b9a25829d160 else 0)))) else (if j < 755 then (if j < 744 then (if j = 743 then 0x800019cd7f9fd827d2189c5c79f98996162 else 0) else (if j < 745 then (if j = 744 then 0x800019b55697da06e28499dbda21839816a else 0) else (if j = 745 then 0x80088ffc196aa275b2ad975886be456f254 else 0))) else (if j < 757 then (if j = 755 then 0x80001979889716d8ae249a9cb9e1969a950 else 0) else (if j < 758 then (if j = 757 then 0x80001965bc9e572825f6995d69d59c94d5d else 0) else (if j = 758 then 0x800019b5619b1757866e995c1a398a99557 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 468 oHint uHint (468+k)) 304 11 := by
  decide +kernel


theorem checked : Rows 468 469 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row468

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
