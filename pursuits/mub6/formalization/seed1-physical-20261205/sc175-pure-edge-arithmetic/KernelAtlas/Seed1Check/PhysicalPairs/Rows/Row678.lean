import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row678

private def oHint (j : Nat) : Nat := (if j < 705 then (if j < 701 then (if j < 699 then (if j = 694 then 0x3e134ca09b90751006b0d05215639f0c69b else 0) else (if j = 699 then 0x38d1bcd87979f5b0aeead114d4f7b6006a0 else 0)) else (if j < 702 then (if j = 701 then 0x4154be406a7b339006e1c45864f76e1129e else 0) else (if j < 704 then (if j = 702 then 0x3f12fb7d4e71b31006e1df50a50388052bf else 0) else (if j = 704 then 0x3e563c75545eb2d006e9dbd464875706adb else 0)))) else (if j < 746 then (if j < 706 then (if j = 705 then 0x3e534c8d204e73812b05d555151773006c3 else 0) else (if j < 745 then (if j = 706 then 0x42564e453a4332c006fbcd18f4ab370dac7 else 0) else (if j = 745 then 0x3a97db720d2eb0215309ddd694132f00708 else 0))) else (if j < 747 then (if j = 746 then 0x34dba893521babf1fee1e5d6c33af300750 else 0) else (if j < 748 then (if j = 747 then 0x4518ba030c006f12f2c5d894955af30b6f6 else 0) else (if j = 748 then 0x3d1a1813ca046ec28a95ed523482f500727 else 0)))))

private def uHint (j : Nat) : Nat := (if j = 710 then 0x8003480a1b83ccd7a312d269e0064372213 else 0)

private theorem pass000 :
    segment (fun k => checkPair 678 oHint uHint (678+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 678 oHint uHint (678+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 678 oHint uHint (678+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 678 oHint uHint (678+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 678 oHint uHint (678+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 678 oHint uHint (678+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 678 oHint uHint (678+k)) 96 9 := by
  decide +kernel


theorem checked : Rows 678 679 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row678

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
