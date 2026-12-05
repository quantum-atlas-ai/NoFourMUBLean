import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row637

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 732 then (if j < 719 then (if j < 671 then (if j = 670 then 0x80001aee9383d8228678acedd615d26818f else 0) else (if j < 692 then (if j = 671 then 0x800018d691616693be58aaed961dd265d95 else 0) else (if j = 692 then 0x803dd441cca6152f99547e96276d08ffdd2 else 0))) else (if j < 724 then (if j < 720 then (if j = 719 then 0x80001d711156210642a671a8b5da319c18f else 0) else (if j = 720 then 0x803ffcdf2b1861c5a9bda50fcb1da7482e6 else 0)) else (if j < 726 then (if j = 724 then 0x803ffbeb213a5ef521cba80f0aa5a949efc else 0) else (if j = 726 then 0x803ffcd721139f461de9af8f0afd824330d else 0)))) else (if j < 766 then (if j < 737 then (if j = 732 then 0x803ffc3b88181eb521dfaccdeae5974d2f2 else 0) else (if j < 750 then (if j = 737 then 0x803ffd036021dc0595bcb38e3a999a45702 else 0) else (if j = 750 then 0x802ccffc2153e0e8c650905e07b99cb497a else 0))) else (if j < 774 then (if j < 773 then (if j = 766 then 0x800014ae8849a50a7e396427c57a62931f1 else 0) else (if j = 773 then 0x803ba3aa6280144f719f811ae6a9e2ffccf else 0)) else (if j < 779 then (if j = 774 then 0x803bf2822295d62f99aa7fdba681f3ffcbf else 0) else (if j = 779 then 0x80001456a25a664a8ddb6327c5865e90602 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 637 oHint uHint (637+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 637 oHint uHint (637+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 637 oHint uHint (637+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 637 oHint uHint (637+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 637 oHint uHint (637+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 637 oHint uHint (637+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 637 oHint uHint (637+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 637 oHint uHint (637+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 637 oHint uHint (637+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 637 oHint uHint (637+k)) 144 2 := by
  decide +kernel


theorem checked : Rows 637 638 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row637

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
