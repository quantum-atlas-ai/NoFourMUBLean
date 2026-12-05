import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row674

private def oHint (j : Nat) : Nat := (if j = 747 then 0x4b558bca66007292c2cda49d8772d30dac8 else 0)

private def uHint (j : Nat) : Nat := (if j < 754 then (if j < 692 then (if j = 689 then 0x800015e6c37c991b1975582a28557fb1594 else 0) else (if j < 710 then (if j = 692 then 0x80001632589b151b458952abb80983b698b else 0) else (if j = 710 then 0x80001842266bcfa84306acac2255e17364a else 0))) else (if j < 755 then (if j = 754 then 0x800017dde466a548f9f89d1e55d23a71a35 else 0) else (if j < 756 then (if j = 755 then 0x80001929825ba42966299d1e65aa3479224 else 0) else (if j = 756 then 0x80001815ed4a25c8d653949ef5ea3a72243 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 674 oHint uHint (674+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 674 oHint uHint (674+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 674 oHint uHint (674+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 674 oHint uHint (674+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 674 oHint uHint (674+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 674 oHint uHint (674+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 674 oHint uHint (674+k)) 96 13 := by
  decide +kernel


theorem checked : Rows 674 675 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row674

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
