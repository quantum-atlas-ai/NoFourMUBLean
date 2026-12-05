import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row669

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 715 then (if j < 682 then (if j < 676 then (if j < 675 then (if j = 672 then 0x803ef2169086d74ffd4d69922704fbf1ab9 else 0) else (if j = 675 then 0x803fa1ce2da6d90ffd286c91f6f8e2f32c4 else 0)) else (if j < 679 then (if j = 676 then 0x803ff23618a715bfad6a6c1246d903f0eb1 else 0) else (if j = 679 then 0x803ff365b9a657dfa9636e11b700ebf8a9f else 0))) else (if j < 686 then (if j < 685 then (if j = 682 then 0x803ff2818ec5983f59576f9286d8f0ef2b7 else 0) else (if j = 685 then 0x803ff508e5c716fe99a0721296e8fef2a8c else 0)) else (if j < 687 then (if j = 686 then 0x803ff55c66e5d8ce1d9275d286e8e5ed2ab else 0) else (if j = 687 then 0x803ff434e6d917ee558e735356c500e96a5 else 0)))) else (if j < 723 then (if j < 717 then (if j < 716 then (if j = 715 then 0x803e592001d0557c6e057913670915e9269 else 0) else (if j = 716 then 0x803ff87802ce178db1c27512b6f4fff3276 else 0)) else (if j < 718 then (if j = 717 then 0x8035aa0401bf9ceafdf57d57775942ca253 else 0) else (if j = 718 then 0x8033ac2801a19c8a22247f1837815ec4e2f else 0))) else (if j < 754 then (if j < 738 then (if j = 723 then 0x80303d68018e20794e198399f7a96bb7a21 else 0) else (if j = 738 then 0x803b9376cd5715bfb5b47c93976957ffda2 else 0)) else (if j < 756 then (if j = 754 then 0x8000146e9165a3c9a61b5fe625964095224 else 0) else (if j = 756 then 0x800014b28d53e2c9c25f5ee6559a3a99a19 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 669 oHint uHint (669+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 669 oHint uHint (669+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 669 oHint uHint (669+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 669 oHint uHint (669+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 669 oHint uHint (669+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 669 oHint uHint (669+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 669 oHint uHint (669+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 669 oHint uHint (669+k)) 112 2 := by
  decide +kernel


theorem checked : Rows 669 670 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row669

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
