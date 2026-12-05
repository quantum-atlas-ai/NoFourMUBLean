import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row603

private def oHint (j : Nat) : Nat := (if j = 710 then 0x9daf5259deacae747ad211551aebff66a15 else 0)

private def uHint (j : Nat) : Nat := (if j < 671 then (if j < 617 then (if j < 612 then (if j < 610 then (if j < 609 then (if j = 608 then 0x803ff670c181fb0805f154ed09fd07a05d1 else 0) else (if j = 609 then 0x803ff7e04d787ce96db949ee49e10ea65ce else 0)) else (if j < 611 then (if j = 610 then 0x803ff6251799f4c729e8522c0a491da39b7 else 0) else (if j = 611 then 0x803ff708d684f678a1cc4b2cda211ea59c5 else 0))) else (if j < 615 then (if j < 613 then (if j = 612 then 0x803ff698ed87f4284dfd55ad99c1199bdd5 else 0) else (if j = 613 then 0x803ff6b546a86eb6cdcf5a2c39d5289f5bb else 0)) else (if j < 616 then (if j = 615 then 0x803ff7dd32a3b2f6c16e506aca2524ab5b9 else 0) else (if j = 616 then 0x803ff810d487ba27d17a57ac49a506a49da else 0)))) else (if j < 648 then (if j < 646 then (if j < 629 then (if j = 617 then 0x803ff76c8989bcb805b1492eda5106aa5a5 else 0) else (if j = 629 then 0x80363549697b14bffe04569c6609f5da9f2 else 0)) else (if j < 647 then (if j = 646 then 0x80001722279d99ba6d6676206905869a1fa else 0) else (if j = 647 then 0x800015ea7495974bf14c766018e17999a16 else 0))) else (if j < 651 then (if j < 650 then (if j = 648 then 0x800015b66e92521c51a5795fc8e58096e13 else 0) else (if j = 650 then 0x800016da189f513c518b7b1eb9098b9a9fc else 0)) else (if j < 670 then (if j = 651 then 0x8000171621a1d20b35a3789fe9318d979f2 else 0) else (if j = 670 then 0x803ff839cc69d3c6a79740a2484e7f54aec else 0))))) else (if j < 768 then (if j < 762 then (if j < 712 then (if j < 711 then (if j = 671 then 0x803ff795f7559c773f364424a8e263516c1 else 0) else (if j = 711 then 0x80001475049ae6c9e28f61139899ff9d6af else 0)) else (if j < 759 then (if j = 712 then 0x8000122cc0bf689a72925ed46881e7a3eb6 else 0) else (if j = 759 then 0x800018e94d9be8555a30ac8d09126d52e7e else 0))) else (if j < 764 then (if j < 763 then (if j = 762 then 0x80001735c08fe719b959b08e38425660667 else 0) else (if j = 763 then 0x80001705cb576689565c6851f8c21396e9f else 0)) else (if j < 765 then (if j = 764 then 0x8000193a042926c8e6686a10e8ea1f92aa2 else 0) else (if j = 765 then 0x8000faa6600069a84a4d714ff8f6238ee9a else 0)))) else (if j < 772 then (if j < 770 then (if j < 769 then (if j = 768 then 0x8000143d7d8aa59a3e6565130895fb9e6a5 else 0) else (if j = 769 then 0x800016713f78e4a98e95629288b60c996b1 else 0)) else (if j < 771 then (if j = 770 then 0x800014813495a3ba3a8d61d2f899f49fab4 else 0) else (if j = 771 then 0x800012954f9fa68a768b6392f885f09faba else 0))) else (if j < 774 then (if j < 773 then (if j = 772 then 0x80001535d55e65ea2a816790f8a20a9aab4 else 0) else (if j = 773 then 0x800013e1ad84234aa67265d22891f39feb1 else 0)) else (if j < 775 then (if j = 774 then 0x800012016fa4a52afa736293c885e0a46ae else 0) else (if j < 776 then (if j = 775 then 0x800014ed8980665986766692f8ae0198eab else 0) else (if j = 776 then 0x800015f9b46e6329d27366d288c201996a4 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 603 oHint uHint (603+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 603 oHint uHint (603+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 603 oHint uHint (603+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 603 oHint uHint (603+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 603 oHint uHint (603+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 603 oHint uHint (603+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 603 oHint uHint (603+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 603 oHint uHint (603+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 603 oHint uHint (603+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 603 oHint uHint (603+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 603 oHint uHint (603+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 603 oHint uHint (603+k)) 176 4 := by
  decide +kernel


theorem checked : Rows 603 604 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row603

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
