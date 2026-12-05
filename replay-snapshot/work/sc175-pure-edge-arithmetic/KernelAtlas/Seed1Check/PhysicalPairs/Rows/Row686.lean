import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row686

private def oHint (j : Nat) : Nat := (if j < 748 then (if j < 746 then (if j < 706 then (if j = 701 then 0x355e4ec4c1566e80074aa865840afd136dc else 0) else (if j = 706 then 0x365e9ed9502bedf00767a3e7d412d015ee9 else 0)) else (if j < 747 then (if j = 746 then 0x24a18a570c05ab30ff59b42792aac50075f else 0) else (if j = 747 then 0x3f5f7c0684006aa2cf1ba125f4d2961faeb else 0))) else (if j < 750 then (if j < 749 then (if j = 748 then 0x35602abf04006bf1df17ad6673eaa713b0b else 0) else (if j = 749 then 0x356076e7ff00e8e386d9b124b3f68d1332a else 0)) else (if j < 751 then (if j = 750 then 0x4a1fb473ff2fe4f5b66ea92285366d2cad1 else 0) else (if j = 751 then 0x511e948bff2b6725c253af5f35da752f6b1 else 0))))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 686 oHint uHint (686+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 686 oHint uHint (686+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 686 oHint uHint (686+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 686 oHint uHint (686+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 686 oHint uHint (686+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 686 oHint uHint (686+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 686 oHint uHint (686+k)) 96 1 := by
  decide +kernel


theorem checked : Rows 686 687 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row686

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
