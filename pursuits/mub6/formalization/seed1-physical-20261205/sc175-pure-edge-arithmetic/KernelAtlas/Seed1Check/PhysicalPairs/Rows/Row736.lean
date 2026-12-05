import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row736

private def oHint (j : Nat) : Nat := (if j < 768 then (if j < 764 then (if j = 763 then 0xbb2eeffda419994b917eef1902956fc3d99 else 0) else (if j < 765 then (if j = 764 then 0xb7ee0ffddc04d9dba18ef818627d92ba989 else 0) else (if j = 765 then 0xb02d8ffda3139a5ae5afec5633c17cb55b3 else 0))) else (if j < 773 then (if j < 772 then (if j = 768 then 0xbf6f7ffda122d84ba569df5ab26d73d3985 else 0) else (if j = 772 then 0xb82eaffdb11398fb5d9bdad8a3ad7dc8d88 else 0)) else (if j < 777 then (if j = 773 then 0xbd6f7ffdbd1cd75ba175d959d2ad97d8565 else 0) else (if j = 777 then 0xba31bff5782ad5dbf583ffd422416fca59e else 0))))

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 742 then (if j = 741 then 0x803765925b8c5a69bdfbffdf82da3040e27 else 0) else (if j < 743 then (if j = 742 then 0x8038758e4278d9dab230ffdfd342283ba26 else 0) else (if j = 743 then 0x8037e6668d881899c1c1ffde62b2403e23e else 0))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x8037257aaf8b569a45cdffdd82da3e40e3a else 0) else (if j = 758 then 0x803815ae70875559f238ffde3356383ce26 else 0)) else (if j < 762 then (if j = 759 then 0x8038a5aaab7f54aaddedffda84022e3de3c else 0) else (if j = 762 then 0x80394472eb74961cc19affdac37a2f3ea56 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 736 oHint uHint (736+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 736 oHint uHint (736+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 736 oHint uHint (736+k)) 32 15 := by
  decide +kernel


theorem checked : Rows 736 737 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 (append_segment pass016 pass032))

end Row736

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
