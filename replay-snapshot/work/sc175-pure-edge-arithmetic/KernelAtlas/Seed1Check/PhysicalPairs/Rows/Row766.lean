import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row766

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 772 then (if j < 770 then (if j < 769 then (if j = 768 then 0x803ffd0db64b2244e2844a2f956955b9252 else 0) else (if j = 769 then 0x803fff05bf2e1fe43ac54ab0755d52bde36 else 0)) else (if j < 771 then (if j = 770 then 0x803ffcb9a350ddc512d44a30d50963bb640 else 0) else (if j = 771 then 0x803ffbe997659fc4faa54f6f254149c1a35 else 0))) else (if j < 775 then (if j < 773 then (if j = 772 then 0x803fff01de259fe4f694476eb5fd53c421d else 0) else (if j = 773 then 0x803ffca5e045dce58ab545ef557972bca39 else 0)) else (if j < 776 then (if j = 775 then 0x803ffe2dd04c21c37e7f4dae658d3dc1645 else 0) else (if j < 777 then (if j = 776 then 0x803ffe82012fdd745aba446f45a16dbc63d else 0) else (if j = 777 then 0x803fff721d23e1d3be6e416e06416fb6e49 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 766 oHint uHint (766+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 766 oHint uHint (766+k)) 16 1 := by
  decide +kernel


theorem checked : Rows 766 767 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 pass016)

end Row766

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
