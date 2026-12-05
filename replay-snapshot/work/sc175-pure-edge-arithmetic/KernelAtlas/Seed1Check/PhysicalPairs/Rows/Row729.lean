import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row729

private def oHint (j : Nat) : Nat := (if j < 768 then (if j < 764 then (if j = 763 then 0xca31efc1e10719ad951affd9f0f56bd9161 else 0) else (if j < 765 then (if j = 764 then 0xbd6e9ed61d005b1ce548f51a51cd9ec6966 else 0) else (if j = 765 then 0xb8b07ff9d70059bc7d72fe1612696fc4996 else 0))) else (if j < 772 then (if j = 768 then 0xd2b2effde20d98ddccefef5bd0bd76ec53e else 0) else (if j < 777 then (if j = 772 then 0xc3712f91f300598d0951e7d9527985d7d54 else 0) else (if j = 777 then 0xbaf28eb9b52a562d1d4effd611a979cf18a else 0))))

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff51aa188d8e9c9f7ea17e42dfa55a88 else 0) else (if j = 742 then 0x803ff5327a6d188afe41e557b509ef51284 else 0)) else (if j < 752 then (if j = 743 then 0x803ff63ee08296d9b9afe49674261154aa4 else 0) else (if j < 755 then (if j = 752 then 0x803ff416c375197bbde3e857a46def53a98 else 0) else (if j = 755 then 0x803ff49ae46594bc1a12e29754a2054eaa5 else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803ff4e31387d38a89bfec15b3f610546a1 else 0) else (if j = 758 then 0x803ff54eb681524a024fea96a4a20a50a7f else 0)) else (if j < 761 then (if j = 759 then 0x803ff566fa7651fb0df4ecd474ea084f68f else 0) else (if j < 762 then (if j = 761 then 0x803ff4c34a78d6dc1536ea94640206562bd else 0) else (if j = 762 then 0x803ff3e74268941d4198e7d5f45e064feb1 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 729 oHint uHint (729+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 729 oHint uHint (729+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 729 oHint uHint (729+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 729 oHint uHint (729+k)) 48 6 := by
  decide +kernel


theorem checked : Rows 729 730 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row729

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
