import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row567

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 713 then (if j < 684 then (if j < 658 then (if j = 576 then 0x803ffa2594779976c6b9982e74ed62be520 else 0) else (if j < 682 then (if j = 658 then 0x803ff80d0e74198a8adf8ce9e531d6b8928 else 0) else (if j = 682 then 0x8000148faf6a23d7d9536d789855b176923 else 0))) else (if j < 685 then (if j = 684 then 0x800019ef5e24a9e6d14d6e378875b575925 else 0) else (if j < 710 then (if j = 685 then 0x800015237f62a36819736bf69865bd7952d else 0) else (if j = 710 then 0x803ff25e8a78e938ca3de42975d443a019d else 0)))) else (if j < 721 then (if j < 714 then (if j = 713 then 0x80001863225a67e6315c6bb7889dba75120 else 0) else (if j < 716 then (if j = 714 then 0x80001dca7d222db5a9546d35387dc275d3a else 0) else (if j = 716 then 0x800016a31d68a4a7cd606a356869c57a538 else 0))) else (if j < 764 then (if j < 730 then (if j = 721 then 0x80001da93a78a9c5299b68b1a865e97b14e else 0) else (if j = 730 then 0x80001eb5875beba47d8d67b18875ec7b94c else 0)) else (if j < 765 then (if j = 764 then 0x802e7dab00005ce71a07aa2b7535188b605 else 0) else (if j = 765 then 0x802c3e16d800603699fba76975c53087e03 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 567 oHint uHint (567+k)) 208 8 := by
  decide +kernel


theorem checked : Rows 567 568 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row567

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
