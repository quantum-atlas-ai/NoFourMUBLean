import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row722

private def oHint (j : Nat) : Nat := (if j = 765 then 0xad2e5fe607005c3b057ce158c33191bf59e else 0)

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803b85928e879929adf5ffd9534e1244a7f else 0) else (if j = 742 then 0x803c6592716f18aace34ffd8d3ea0a3ea80 else 0)) else (if j < 752 then (if j = 743 then 0x803c367eca825709b5b1ffd7b32a264169b else 0) else (if j < 755 then (if j = 752 then 0x803c24aaac76998b69e1ffd8d3820a4268d else 0) else (if j = 755 then 0x803d64fad368d4ebf205ffd813921d3b69e else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803b956eed87548a51c1ffd7733e2444a91 else 0) else (if j = 758 then 0x803be5bea1815359e23fffd843ba1e40e78 else 0)) else (if j < 761 then (if j = 759 then 0x803cd5c2e17812baddefffd674061941e82 else 0) else (if j < 762 then (if j = 761 then 0x803ba5531d7ad76bad46ffd603461b462a8 else 0) else (if j = 762 then 0x803f242b386a93ad518bffd7136e1a40ea4 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 722 oHint uHint (722+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 722 oHint uHint (722+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 722 oHint uHint (722+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 722 oHint uHint (722+k)) 48 13 := by
  decide +kernel


theorem checked : Rows 722 723 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row722

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
