import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row583

private def oHint (j : Nat) : Nat := (if j = 634 then 0x7cee4740f3cd6a36b1c09462a64cfe3c7ff else 0)

private def uHint (j : Nat) : Nat := (if j < 741 then (if j < 669 then (if j < 614 then (if j < 612 then (if j = 607 then 0x800018e1e48f592856066aa549b4d0c59ad else 0) else (if j < 613 then (if j = 612 then 0x800015ca458d138b95f85de6b898b7a9a9b else 0) else (if j = 613 then 0x800016168b9d0faa09ff5da75908e49ea76 else 0))) else (if j < 662 then (if j < 631 then (if j = 614 then 0x800016be88930e7a36075ba758e4ea9f27f else 0) else (if j = 631 then 0x8000183e0d431e4ae63c50e656230a9696f else 0)) else (if j < 663 then (if j = 662 then 0x800019b55f9511b7eec99a1758cccab4257 else 0) else (if j = 663 then 0x800018e1578d5227ff1c9657189cb1bfa5f else 0)))) else (if j < 682 then (if j < 672 then (if j = 669 then 0x800018c15291d4876b169597a8b4adbd262 else 0) else (if j < 675 then (if j = 672 then 0x8000116bc56f1a9a85c663a688a2a34e607 else 0) else (if j = 675 then 0x8000116b54945dca398661a6988ec8535da else 0))) else (if j < 686 then (if j < 683 then (if j = 682 then 0x8000112aeab29cea259d61e5e8b6b8561e3 else 0) else (if j = 683 then 0x800011c2e5b1da89b5c263a538ca9b54205 else 0)) else (if j < 687 then (if j = 686 then 0x8000134a01d11f2915a964a5088abd5a9db else 0) else (if j = 687 then 0x800011c26ec95ca9bdb8632518d6aa571ee else 0))))) else (if j < 755 then (if j < 744 then (if j < 742 then (if j = 741 then 0x800019b22b9e6704057c9c6699a92e799a3 else 0) else (if j < 743 then (if j = 742 then 0x800019b21986a52509cb9c25f96d60741a3 else 0) else (if j = 743 then 0x80001a224d9ea624413da1a6d9993b72d9c else 0))) else (if j < 753 then (if j < 752 then (if j = 744 then 0x80001a662992a62335c39f26e9795075590 else 0) else (if j = 752 then 0x80001906508f65a5c5679aa6598d4b75da9 else 0)) else (if j < 754 then (if j = 753 then 0x800019167698e6a600f99d6679a132761ae else 0) else (if j = 754 then 0x800018568d9224768d2c98e6f99d44769a5 else 0)))) else (if j < 758 then (if j < 756 then (if j = 755 then 0x8000191a5984e2c6997d9b6619756b709a8 else 0) else (if j < 757 then (if j = 756 then 0x800018c6847da386957899a70969786f999 else 0) else (if j = 757 then 0x8000194e7c9d2475292b9ce759b13a74d9a else 0))) else (if j < 760 then (if j < 759 then (if j = 758 then 0x800019be3492639491b59ba6b98d5374d9a else 0) else (if j = 759 then 0x8000199e748a6325397b9d271979796d98b else 0)) else (if j < 761 then (if j = 760 then 0x800018ae897f64e7652a9ae6497562715ac else 0) else (if j = 761 then 0x80001912b697258650c09e67899d3a725a0 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 583 oHint uHint (583+k)) 192 8 := by
  decide +kernel


theorem checked : Rows 583 584 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row583

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
