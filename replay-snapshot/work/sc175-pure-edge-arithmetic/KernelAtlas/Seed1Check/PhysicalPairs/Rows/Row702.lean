import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row702

private def oHint (j : Nat) : Nat := (if j < 717 then (if j < 714 then (if j = 713 then 0xc89a6cea700b75709ec9c6956692cf00721 else 0) else (if j = 714 then 0xb15b0b92c3007234064ab5d4c84693206be else 0)) else (if j < 718 then (if j = 717 then 0xccdebc266a1572313ee4c159459ebf00742 else 0) else (if j < 723 then (if j = 718 then 0xbe9dfb12c5006f638ab4ba18a6b69511f07 else 0) else (if j = 723 then 0xc2a1b9eb48006dc352a3bb5a561e801032a else 0))))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 702 oHint uHint (702+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 702 oHint uHint (702+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 702 oHint uHint (702+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 702 oHint uHint (702+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 702 oHint uHint (702+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 702 oHint uHint (702+k)) 80 1 := by
  decide +kernel


theorem checked : Rows 702 703 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row702

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
