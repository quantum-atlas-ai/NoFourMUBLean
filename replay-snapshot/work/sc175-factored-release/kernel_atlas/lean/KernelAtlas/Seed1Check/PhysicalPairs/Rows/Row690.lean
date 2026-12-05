import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row690

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 767 then (if j < 709 then (if j = 708 then 0x803ff74d4a8684afa2a51de2c9fda5fe93a else 0) else (if j = 709 then 0x803e66812786cb6f26a91ee4c9a58bffd3e else 0)) else (if j < 781 then (if j = 767 then 0x80001939735ba7c84e45a3d3974e3981226 else 0) else (if j < 782 then (if j = 781 then 0x80001a152964e4e8c641aad2a7462b85617 else 0) else (if j = 782 then 0x80001a19127567481e1aae1297322b85213 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 690 oHint uHint (690+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 690 oHint uHint (690+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 690 oHint uHint (690+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 690 oHint uHint (690+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 690 oHint uHint (690+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 690 oHint uHint (690+k)) 80 13 := by
  decide +kernel


theorem checked : Rows 690 691 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row690

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
