import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row667

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 738 then (if j < 687 then (if j < 682 then (if j = 676 then 0x803de2b1cdac572f5d858218e59519ffde9 else 0) else (if j < 685 then (if j = 682 then 0x803e531544c7d96f1976869995750bffde3 else 0) else (if j = 685 then 0x803df5c497cad85e21c0895a657929ffdac else 0))) else (if j < 710 then (if j = 687 then 0x803ff4b492dcd8ce61a98b5a554512ffdc6 else 0) else (if j < 716 then (if j = 710 then 0x8000186a38835024e772b0305581cd6098a else 0) else (if j = 716 then 0x803a290001c699fc7dea8b9be5bd4feed98 else 0)))) else (if j < 756 then (if j < 752 then (if j = 738 then 0x803aa33ec960d61f29bd88da15f9aaffd10 else 0) else (if j < 754 then (if j = 752 then 0x800014fe6c602519263e6ba9a47a69971d2 else 0) else (if j = 754 then 0x800013fea160a459da27692a841e709a1d2 else 0))) else (if j < 761 then (if j = 756 then 0x800014429c4f6389e669682ae41a6f9e1c2 else 0) else (if j < 762 then (if j = 761 then 0x800014fe9f6624e995da68aa448a6e93dd9 else 0) else (if j = 762 then 0x80001456a657a2ba4a2d63e9a45a6e9ddd9 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 667 oHint uHint (667+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 667 oHint uHint (667+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 667 oHint uHint (667+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 667 oHint uHint (667+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 667 oHint uHint (667+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 667 oHint uHint (667+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 667 oHint uHint (667+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 667 oHint uHint (667+k)) 112 4 := by
  decide +kernel


theorem checked : Rows 667 668 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row667

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
