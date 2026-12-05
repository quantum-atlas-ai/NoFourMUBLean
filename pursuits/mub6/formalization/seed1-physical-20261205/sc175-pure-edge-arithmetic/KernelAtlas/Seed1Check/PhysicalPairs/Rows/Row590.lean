import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row590

private def oHint (j : Nat) : Nat := (if j < 749 then (if j < 748 then (if j = 747 then 0x4edf4ffdb809238512a99bd988bca8d8db5 else 0) else (if j = 748 then 0x4cdf5ee649006544c67a9d1a68a0bae1573 else 0)) else (if j < 750 then (if j = 749 then 0x4c5e59d36b06230666458c9d28e4aeffd0d else 0) else (if j = 750 then 0x551e8593ff30e04785f9835ff8ece4f8cec else 0)))

private def uHint (j : Nat) : Nat := (if j < 644 then (if j < 629 then (if j < 627 then (if j = 624 then 0x8000158e398bcf6cb21253e3c8c48dd1671 else 0) else (if j = 627 then 0x800015b21c990ecd11e252a3690487d4667 else 0)) else (if j < 633 then (if j = 629 then 0x800014d5f3910fee26084fe348d05de366f else 0) else (if j < 643 then (if j = 633 then 0x8000117fb4701b59f5f26be1391e0373627 else 0) else (if j = 643 then 0x800019352797507837168cd5291d01d6dd7 else 0)))) else (if j < 691 then (if j < 689 then (if j = 644 then 0x8000199d2c9e0c97d3359093b93ce9d89e8 else 0) else (if j < 690 then (if j = 689 then 0x800013538c7519b9cdb76aa0c915f873a3e else 0) else (if j = 690 then 0x8000117b52959a5a25c769a0b93a0872630 else 0))) else (if j < 692 then (if j = 691 then 0x8000118fd86c5919c2086be02939f173a40 else 0) else (if j < 708 then (if j = 692 then 0x800012d33e9295ca71c7691f9949df76e57 else 0) else (if j = 708 then 0x80001941489f0b97d73b8f539938f7d31f8 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 590 oHint uHint (590+k)) 192 1 := by
  decide +kernel


theorem checked : Rows 590 591 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row590

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
