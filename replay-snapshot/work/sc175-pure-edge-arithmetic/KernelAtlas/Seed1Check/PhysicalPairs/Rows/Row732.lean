import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row732

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff5428c82d85a3a09d2db76bdcc3e692 else 0) else (if j = 742 then 0x803ff55a6767182b6a4fcddb7785c339a8e else 0)) else (if j < 752 then (if j = 743 then 0x803ff662cb7c562a21c4cd5a06ade33d6ae else 0) else (if j < 755 then (if j = 752 then 0x803ff452aa6f190c09f9cfdb66f9c13d6a1 else 0) else (if j = 755 then 0x803ff4daca60147c4e29c99b3721d9386ad else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803ff516fc8252ead5d5d3d98679e23e2a9 else 0) else (if j = 758 then 0x803ff57aa27b91da6a5dd45a670dde39e88 else 0)) else (if j < 761 then (if j = 759 then 0x803ff59ee270d18b4e0ad8d83701de3c692 else 0) else (if j < 762 then (if j = 761 then 0x803ff5033173963c4d4fd1184689d6412c6 else 0) else (if j = 762 then 0x803ff43f246413bd49b5d3596669dd3feb1 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 732 oHint uHint (732+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 732 oHint uHint (732+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 732 oHint uHint (732+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 732 oHint uHint (732+k)) 48 3 := by
  decide +kernel


theorem checked : Rows 732 733 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row732

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
