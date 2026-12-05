import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row534

private def oHint (j : Nat) : Nat := (if j < 568 then (if j < 565 then (if j < 563 then (if j = 562 then 0x4b6777e3ff590e35ba4e2429d6163c77b2b else 0) else (if j < 564 then (if j = 563 then 0x48e7e7e7ff4d4e25d6771e2c05da3379f2f else 0) else (if j = 564 then 0x47a887dfff46cf05de811f2bb5fa337533a else 0))) else (if j < 566 then (if j = 565 then 0x48e88867ff508e3572601c2cb5ee327b322 else 0) else (if j < 567 then (if j = 566 then 0x4328083bff454bc5c6a817aed5b6367772c else 0) else (if j = 567 then 0x4ba6f88bff600b95724122ea56324c78b0d else 0)))) else (if j < 571 then (if j < 569 then (if j = 568 then 0x46a818d3ff544b055a6d1aee75c2327bb14 else 0) else (if j < 570 then (if j = 569 then 0x48e6e863ff574a95c26c20ac25e23c79b19 else 0) else (if j = 570 then 0x4a2907bfff4c5055ca6322ac55b2107c73c else 0))) else (if j < 573 then (if j < 572 then (if j = 571 then 0x48a7d83bff548ca5ae661f2d9596217eb22 else 0) else (if j = 572 then 0x4aa7678bff554df60a64282ad5b22079739 else 0)) else (if j < 574 then (if j = 573 then 0x4ce7b83bff5f8e755e3024eb25e2287eb19 else 0) else (if j = 574 then 0x48a8181fff574de5725a22ebb5e22e7832b else 0)))))

private def uHint (j : Nat) : Nat := (if j < 725 then (if j < 710 then (if j < 631 then (if j < 630 then (if j = 576 then 0x803ff3daa8821ffd091bafe534397d63ed4 else 0) else (if j = 630 then 0x803ff7e07d967157564a6cbc082c819999e else 0)) else (if j < 632 then (if j = 631 then 0x803ff93c7678f5b931b36cbb87f8759d5b0 else 0) else (if j < 658 then (if j = 632 then 0x803ff65c979a2b68e67b733c77cc888e5ba else 0) else (if j = 658 then 0x803ff2a62888d95fa98ab46114d5de506c8 else 0)))) else (if j < 721 then (if j < 720 then (if j = 710 then 0x803ff7de337d49a607c32ff5279e1372e2c else 0) else (if j = 720 then 0x80001670ed8ea5498686525d488de4a025c else 0)) else (if j < 722 then (if j = 721 then 0x800018b14464a718d65a52dd58b6029ba42 else 0) else (if j < 724 then (if j = 722 then 0x800017e94e6465c94a7a505ce8aa019d650 else 0) else (if j = 724 then 0x800014e4f4a524e9be7e565d7885caa0a65 else 0))))) else (if j < 732 then (if j < 727 then (if j < 726 then (if j = 725 then 0x800015c1468a26198e5c551d389ded9e24e else 0) else (if j = 726 then 0x80001419179a25ba7e7d519cb87ddea4662 else 0)) else (if j < 729 then (if j = 727 then 0x800018059354a829364c525c88be0f9be41 else 0) else (if j < 731 then (if j = 729 then 0x800015d95a7864da3674501c889df6a2654 else 0) else (if j = 731 then 0x80001b45f301ab790643539b48e62299a3c else 0)))) else (if j < 737 then (if j < 733 then (if j = 732 then 0x80001511648de3d9c671555d088de39ea5c else 0) else (if j < 734 then (if j = 733 then 0x800016cda16165599e6b51dc88aa049d64d else 0) else (if j = 734 then 0x800014fda17ae5aa0a5954dc989df69ea4e else 0))) else (if j < 738 then (if j = 737 then 0x800014398794632a664d569d4891d7a1653 else 0) else (if j < 739 then (if j = 738 then 0x80001431ba77e48ac262535bf891f3a2a53 else 0) else (if j = 739 then 0x80001681b56a6649c22f559c98b6019de3c else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 534 oHint uHint (534+k)) 240 9 := by
  decide +kernel


theorem checked : Rows 534 535 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240))))

end Row534

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
