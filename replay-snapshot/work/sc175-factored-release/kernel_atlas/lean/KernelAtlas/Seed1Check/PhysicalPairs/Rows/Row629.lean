import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row629

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 668 then (if j < 662 then (if j < 659 then (if j < 634 then (if j = 633 then 0x803ffad5b3576ce5ce044816bc8a11b7953 else 0) else (if j = 634 then 0x803ffb79db512c84662c49559c9a38b4144 else 0)) else (if j < 660 then (if j = 659 then 0x80001831c97b5be84a6e651f295575addf2 else 0) else (if j < 661 then (if j = 660 then 0x8000183e05716137922f691f598181ae5c5 else 0) else (if j = 661 then 0x800017ddd37fe0a6fe6e671e29859bae5c8 else 0)))) else (if j < 665 then (if j < 663 then (if j = 662 then 0x80001931b787d9e7ae52699ee9498aa5def else 0) else (if j < 664 then (if j = 663 then 0x80001805c980d73812bb639f18f57dad60c else 0) else (if j = 664 then 0x800018f1d47cde076a416adef96989a9dd4 else 0))) else (if j < 666 then (if j = 665 then 0x80001941f08ede9709d86cdf59b99e9f9c3 else 0) else (if j < 667 then (if j = 666 then 0x800018aa0686d7f78a536960292d89a4de7 else 0) else (if j = 667 then 0x8000190e21831ed691fe6fe049719e9f9bc else 0))))) else (if j < 764 then (if j < 691 then (if j < 669 then (if j = 668 then 0x800017e61985e08716086a5ff9a59ca2dc1 else 0) else (if j < 689 then (if j = 669 then 0x800017e5d88e5c766e9366de5949afa7dd9 else 0) else (if j = 689 then 0x803ffc655d656c94f9fa4096bc822cb4961 else 0))) else (if j < 697 then (if j = 691 then 0x803ffbc5bc5e28e46a3c47d75c3a35b653f else 0) else (if j < 763 then (if j = 697 then 0x803ffd2d464ca9955a5844995c9a1facd51 else 0) else (if j = 763 then 0x80001ea62a0b6436f9fd9298c5d5faa0238 else 0)))) else (if j < 769 then (if j < 765 then (if j = 764 then 0x800a4ec2440062a7161b8f1b466de09aa29 else 0) else (if j < 766 then (if j = 765 then 0x800d8e9a4e006536a60d8c5b46f1e697e1c else 0) else (if j = 766 then 0x800019a92f40e4ca3a8c97d2a4da5aa5652 else 0))) else (if j < 772 then (if j = 769 then 0x80001de20c19dfa7b62e9119a579f59fe4b else 0) else (if j < 776 then (if j = 772 then 0x80001d062015e2b7aa3291d825e6109b63f else 0) else (if j = 776 then 0x80001d6a0526dec7be2b95598599f89c241 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 629 oHint uHint (629+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 629 oHint uHint (629+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 629 oHint uHint (629+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 629 oHint uHint (629+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 629 oHint uHint (629+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 629 oHint uHint (629+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 629 oHint uHint (629+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 629 oHint uHint (629+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 629 oHint uHint (629+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 629 oHint uHint (629+k)) 144 10 := by
  decide +kernel


theorem checked : Rows 629 630 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row629

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
