import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row764

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 779 then (if j < 767 then (if j = 766 then 0x8037950eb466d8eafa2affe420062d48a73 else 0) else (if j < 778 then (if j = 767 then 0x8036854aa4745c8a51e3fda41006224f26d else 0) else (if j = 778 then 0x8036d56a8e71999a1a3affe3b062254c25c else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0x8035e50ecc769a3a79ddf8a40006304ea77 else 0) else (if j = 780 then 0x8036055a80839c69360efe24c0062650a55 else 0)) else (if j < 782 then (if j = 781 then 0x8035f5ee9f7459f9b20ef764c0063a4ba70 else 0) else (if j = 782 then 0x803455f689845d28dde4f0e590063852664 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 764 oHint uHint (764+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 764 oHint uHint (764+k)) 16 3 := by
  decide +kernel


theorem checked : Rows 764 765 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 pass016)

end Row764

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
