import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row668

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 723 then (if j < 686 then (if j < 679 then (if j < 675 then (if j = 672 then 0x803e02be548557bff9646f98166d30ffdf8 else 0) else (if j < 676 then (if j = 675 then 0x803e02adf5a1995fd1487318964d25ffdf3 else 0) else (if j = 676 then 0x803ee2f1e1a3163fa98171d8963d3fffde2 else 0))) else (if j < 682 then (if j = 679 then 0x803d54757da2d88f25857519365540ffdc3 else 0) else (if j < 685 then (if j = 682 then 0x803f03495ebe587f61717599262133ffddb else 0) else (if j = 685 then 0x803e75e4bbbfd78e6dba7899e62d50ffda4 else 0)))) else (if j < 716 then (if j < 687 then (if j = 686 then 0x803f06383edad8ee2dad7c9a26013affdae else 0) else (if j < 715 then (if j = 687 then 0x803ff4d0b9d257de99a47919e5fd42fe5bf else 0) else (if j = 715 then 0x803bb9a401c3d68c3e157fdb365173f257b else 0))) else (if j < 717 then (if j = 716 then 0x803d090801c2988d3dde7c5ac63563fa187 else 0) else (if j < 718 then (if j = 717 then 0x8034ba5401b6dceb0603829d06b186d519d else 0) else (if j = 718 then 0x8032fc38019e1c9a362c83dd66e59ecf186 else 0))))) else (if j < 754 then (if j < 737 then (if j < 726 then (if j = 723 then 0x80304d60018b60198620881df71d9ac2197 else 0) else (if j < 729 then (if j = 726 then 0x803a6319ff8e16bf25cf7c1b267dc6ffcf8 else 0) else (if j = 729 then 0x803a54363d77156f1dbe7c1a768dbaffd0b else 0))) else (if j < 738 then (if j = 737 then 0x803ac3766085135f6da17dda965dd5ffcf3 else 0) else (if j < 752 then (if j = 738 then 0x803b9346b365158f69b97f9a169db7ffd00 else 0) else (if j = 752 then 0x800014f6765be4e972365d2954ce7da09c4 else 0)))) else (if j < 759 then (if j < 756 then (if j = 754 then 0x800013faab5c640a2a205a2a447a84a35c3 else 0) else (if j < 757 then (if j = 756 then 0x80001442a64ae32a465f596aa47e81a6db3 else 0) else (if j = 757 then 0x8000155a8767a2d916155de905066c9ddd3 else 0))) else (if j < 761 then (if j = 759 then 0x800015967f5921d912595ea8d5125da11d2 else 0) else (if j < 762 then (if j = 761 then 0x800014f6ab61e4b9d9d358ea14ce859d9cb else 0) else (if j = 762 then 0x80001456b052e27a8a2a59e9b49e78a49ca else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 668 oHint uHint (668+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 668 oHint uHint (668+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 668 oHint uHint (668+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 668 oHint uHint (668+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 668 oHint uHint (668+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 668 oHint uHint (668+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 668 oHint uHint (668+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 668 oHint uHint (668+k)) 112 3 := by
  decide +kernel


theorem checked : Rows 668 669 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row668

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
