import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row672

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 695 then (if j < 691 then (if j < 690 then (if j = 689 then 0x80001612a980989b616a4def17157bbcd90 else 0) else (if j = 690 then 0x800015226197d8ab79884aefd6fd7dbe58f else 0)) else (if j < 692 then (if j = 691 then 0x8000157aa57cd8bad9c150ae970d81b65a5 else 0) else (if j < 693 then (if j = 692 then 0x8000168a309fd46b798447f0e6bd7ec1d8b else 0) else (if j = 693 then 0x80001756268dd91abd8a4e6f56bd87bc59c else 0)))) else (if j < 754 then (if j < 710 then (if j = 695 then 0x8000182d8daf57aa799147f1868d88be996 else 0) else (if j < 752 then (if j = 710 then 0x8000186a1e6acf185f0bb369c1d1d778e69 else 0) else (if j = 752 then 0x800019115063a8b81a4a965f241a499221e else 0))) else (if j < 755 then (if j = 754 then 0x800017f5c869a578f201985eb4964089a28 else 0) else (if j < 756 then (if j = 755 then 0x80001945605ea4596235995e845a3b92219 else 0) else (if j = 756 then 0x8000182dcf4d65f8c2608f5f849a428b236 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 672 oHint uHint (672+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 672 oHint uHint (672+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 672 oHint uHint (672+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 672 oHint uHint (672+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 672 oHint uHint (672+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 672 oHint uHint (672+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 672 oHint uHint (672+k)) 96 15 := by
  decide +kernel


theorem checked : Rows 672 673 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row672

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
