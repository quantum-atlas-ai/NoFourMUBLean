import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row616

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 743 then (if j < 675 then (if j < 671 then (if j < 655 then (if j = 637 then 0x80001912159f9e661dc37ce1a9962785950 else 0) else (if j < 656 then (if j = 655 then 0x800015565d92438c22c164a4a8e148b15e3 else 0) else (if j = 656 then 0x800285224395401ccee865a398bd52b39e7 else 0))) else (if j < 672 then (if j = 671 then 0x800014cd67926e681a304a143a1e359d266 else 0) else (if j < 674 then (if j = 672 then 0x803ffba1f62d6ae6c216571e7c9e4393d08 else 0) else (if j = 674 then 0x803ffcc5fd49e934a1f9559eac0a5c99cfe else 0)))) else (if j < 710 then (if j < 676 then (if j = 675 then 0x803ffd099945ad8631b5531f0c3a329e511 else 0) else (if j < 708 then (if j = 676 then 0x803ffbc9cf3ee666c63455a03c2a4495106 else 0) else (if j = 708 then 0x80001875f5a7d316fe66742158c2288a996 else 0))) else (if j < 741 then (if j = 710 then 0x800017ce0a9819c63a7d7260f8da0d8f1a5 else 0) else (if j < 742 then (if j = 741 then 0x80001a1105636788066da415e4269b86e54 else 0) else (if j = 742 then 0x80001a68ce4966f8fec2a694e3beaf82e6e else 0))))) else (if j < 756 then (if j < 752 then (if j < 749 then (if j = 743 then 0x80001a811f63e5c87e33a596143a8e86a54 else 0) else (if j < 750 then (if j = 749 then 0x8031dfe4015b9e24d37f58e2260dc46eb7a else 0) else (if j = 750 then 0x802e9ffc8b32e17583345fa256a1ca72b22 else 0))) else (if j < 754 then (if j = 752 then 0x800019812b5666398656a256742a9583265 else 0) else (if j < 755 then (if j = 754 then 0x8000189d925e633a16159cd7f4be7782262 else 0) else (if j = 755 then 0x800019b13a4ca21aa25da116d42a8480e7e else 0)))) else (if j < 759 then (if j < 757 then (if j = 756 then 0x800018f1864862fa72519ed70492857ea72 else 0) else (if j < 758 then (if j = 757 then 0x8000197d7c6822890a1a9e57a4c27584a57 else 0) else (if j = 758 then 0x80001a151f5c23488694a196144e9184266 else 0))) else (if j < 761 then (if j = 759 then 0x800019c16f5522294e569fd6c4a67781272 else 0) else (if j < 762 then (if j = 761 then 0x80001949aa62a399edc69f5804de6f83a51 else 0) else (if j = 762 then 0x800018c5b652e01b5df69ad8b4e2537e686 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 616 oHint uHint (616+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 616 oHint uHint (616+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 616 oHint uHint (616+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 616 oHint uHint (616+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 616 oHint uHint (616+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 616 oHint uHint (616+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 616 oHint uHint (616+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 616 oHint uHint (616+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 616 oHint uHint (616+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 616 oHint uHint (616+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 616 oHint uHint (616+k)) 160 7 := by
  decide +kernel


theorem checked : Rows 616 617 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row616

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
