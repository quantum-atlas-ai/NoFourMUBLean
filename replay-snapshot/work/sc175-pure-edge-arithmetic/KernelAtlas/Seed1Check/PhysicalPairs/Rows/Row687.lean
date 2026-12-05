import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row687

private def oHint (j : Nat) : Nat := (if j < 750 then (if j < 749 then (if j = 747 then 0x401d1bfa7c006cf2871198a3852a95292f7 else 0) else (if j = 749 then 0x375e6793c9006b130ee0a7239442891eb26 else 0)) else (if j < 751 then (if j = 750 then 0x481e54cbff2666f5327da4a24532702f6d9 else 0) else (if j = 751 then 0x521da487ff2a67f59e54a89f65de6d376b0 else 0)))

private def uHint (j : Nat) : Nat := (if j < 690 then (if j = 689 then 0x8000157ee276998b816b5ddc7b5573ad1b5 else 0) else (if j < 692 then (if j = 690 then 0x80001472a18e195ba5895bdd0b4573ae5b2 else 0) else (if j = 692 then 0x8000159a8195157bc17b599d7b3572b19ac else 0)))

private theorem pass000 :
    segment (fun k => checkPair 687 oHint uHint (687+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 687 oHint uHint (687+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 687 oHint uHint (687+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 687 oHint uHint (687+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 687 oHint uHint (687+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 687 oHint uHint (687+k)) 80 16 := by
  decide +kernel


theorem checked : Rows 687 688 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row687

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
