import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row730

private def oHint (j : Nat) : Nat := (if j < 768 then (if j < 764 then (if j = 763 then 0xb22e5ffdd914596ae588e698930190c0995 else 0) else (if j < 765 then (if j = 764 then 0xae6d7ffa0c0059eaf19ceed842e9afb6989 else 0) else (if j = 765 then 0xa7acdffdd10f1aaa39bae45673f59ab19b3 else 0))) else (if j < 773 then (if j < 772 then (if j = 768 then 0xb6eeeffdd31d583b1572d799c2f593d0d7d else 0) else (if j = 772 then 0xafedfffde10e191acda4d317c4259ac5d86 else 0)) else (if j < 777 then (if j = 773 then 0xb5aefffde817971b2582d218d339b1d5561 else 0) else (if j = 777 then 0xb0712ffda52715bb4593f794e25d8dc7d9a else 0))))

private def uHint (j : Nat) : Nat := (if j < 759 then (if j = 758 then 0x80330636638417596231ffdee2a6673fe0b else 0) else (if j < 762 then (if j = 759 then 0x80341626967e169a35f4ffdc431e5d4061f else 0) else (if j = 762 then 0x8034e50ad175578bf1a5ffdcb2aa5f40634 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 730 oHint uHint (730+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 730 oHint uHint (730+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 730 oHint uHint (730+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 730 oHint uHint (730+k)) 48 5 := by
  decide +kernel


theorem checked : Rows 730 731 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row730

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
