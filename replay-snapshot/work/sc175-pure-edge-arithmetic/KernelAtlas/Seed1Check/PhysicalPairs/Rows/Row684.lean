import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row684

private def oHint (j : Nat) : Nat := (if j < 702 then (if j < 698 then (if j < 694 then (if j = 688 then 0x3b142bf8abac72d00680d5d811e7d220280 else 0) else (if j < 696 then (if j = 694 then 0x3c571c88c091f18006c3da1c411b951dea4 else 0) else (if j = 696 then 0x3a54eb3d1494717006bce4587113c11aa9b else 0))) else (if j < 700 then (if j < 699 then (if j = 698 then 0x35526dc8019f33f006d7ca9f9113e316684 else 0) else (if j = 699 then 0x32157d44837b72b02b0edc601007c00eab8 else 0)) else (if j < 701 then (if j = 700 then 0x36d6ade87178f2a0070adc20504797132be else 0) else (if j = 701 then 0x3e596e64827baf400703c7a510874d262ab else 0)))) else (if j < 745 then (if j < 705 then (if j < 704 then (if j = 702 then 0x3c171b797273eef006f7ea5b207b7e172cd else 0) else (if j = 704 then 0x3c1a9c157f62ae104b01e7df0007411a6e5 else 0)) else (if j < 706 then (if j = 705 then 0x37577d0d2150af70c334e1a0e007710fadd else 0) else (if j = 706 then 0x3f5afeb5184cad90072ccea680171425acd else 0))) else (if j < 747 then (if j < 746 then (if j = 745 then 0x39dc3b0a2b376b51af19e81fc007151630e else 0) else (if j = 746 then 0x381f974f802be732dadaf5dc1006d816349 else 0)) else (if j < 748 then (if j = 747 then 0x3c9bfa7b05006c3276f9f11a813ef911f1c else 0) else (if j = 748 then 0x421dd6ebd21c2963928bffd591aad916f1c else 0)))))

private def uHint (j : Nat) : Nat := (if j = 710 then 0x8008e7d216894f278af0ca2a0006497aa08 else 0)

private theorem pass000 :
    segment (fun k => checkPair 684 oHint uHint (684+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 684 oHint uHint (684+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 684 oHint uHint (684+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 684 oHint uHint (684+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 684 oHint uHint (684+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 684 oHint uHint (684+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 684 oHint uHint (684+k)) 96 3 := by
  decide +kernel


theorem checked : Rows 684 685 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row684

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
