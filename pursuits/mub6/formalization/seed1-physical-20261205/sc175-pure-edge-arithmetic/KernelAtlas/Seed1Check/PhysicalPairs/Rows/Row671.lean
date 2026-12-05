import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row671

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 706 then (if j < 698 then (if j < 693 then (if j < 691 then (if j < 689 then (if j = 688 then 0x80001c521c395f565a638ca7756638781e7 else 0) else (if j = 689 then 0x80001b4a3a3c1d76ea768de725023c7dde5 else 0)) else (if j < 692 then (if j = 691 then 0x80001ae27b389b06d6868fe7b486327f5f7 else 0) else (if j = 692 then 0x80001a6a6739dc37727b8a67b4e239811e8 else 0))) else (if j < 696 then (if j < 694 then (if j = 693 then 0x80001c2208339f77026e8aa7e5664279dd7 else 0) else (if j = 694 then 0x80001c8dfe3960c67a538867e5c240759dc else 0)) else (if j < 697 then (if j = 696 then 0x80001b465a385d76da6a8ae7e5063b7b5ef else 0) else (if j = 697 then 0x80001bae4b2adc37428d8e2764e20a875f3 else 0)))) else (if j < 702 then (if j < 700 then (if j < 699 then (if j = 698 then 0x80001dc9d7251f46ae878d68f5723b741d6 else 0) else (if j = 699 then 0x80001ca9fb2d9ef722718928f55a4f759d2 else 0)) else (if j < 701 then (if j = 700 then 0x80001d99bb2c21b68a76892985e64a6f1c6 else 0) else (if j = 701 then 0x80001f255d3462261a6488e9b632516b5b9 else 0))) else (if j < 704 then (if j < 703 then (if j = 702 then 0x80001b9649349e46e26787a9053e47755e8 else 0) else (if j = 703 then 0x80001b361739dfd7865b8328b59259779cf else 0)) else (if j < 705 then (if j = 704 then 0x80001cdddb376236625a8529960e546cdcb else 0) else (if j = 705 then 0x80001dedb4259fa6d68f88eaf59a556cdc0 else 0))))) else (if j < 763 then (if j < 748 then (if j < 745 then (if j < 707 then (if j = 706 then 0x80068ffcf03da2f5a2878a6ab6de555fda0 else 0) else (if j = 707 then 0x80001a62bf625db621c48be9d62a633de4c else 0)) else (if j < 747 then (if j = 745 then 0x80001e615b34a186968485ec45f6846199e else 0) else (if j = 747 then 0x800d3ffcb94621e63a868a6a672e5d5e192 else 0))) else (if j < 750 then (if j < 749 then (if j = 748 then 0x800bfffcaa486445a28c8aeb175e6c57585 else 0) else (if j = 749 then 0x800bfffcbf41a3e62679896be73e8b53976 else 0)) else (if j < 751 then (if j = 750 then 0x800a9ffcf124a6f6ae6887ac57729050172 else 0) else (if j = 751 then 0x80107ffd0d2c66064a5289e8a802365e1a2 else 0)))) else (if j < 772 then (if j < 765 then (if j < 764 then (if j = 763 then 0x80364def510062a509c58f532b09dd36717 else 0) else (if j = 764 then 0x80322ca34d00639615cc8a54fabde146edc else 0)) else (if j < 769 then (if j = 765 then 0x802f8dab080064559ddf8ed6da99d146ec3 else 0) else (if j = 769 then 0x803a9c57a20061a5b9c18850bb31fd3732d else 0))) else (if j < 776 then (if j < 775 then (if j = 772 then 0x8035bdfb210060456a0191d37ad9e238707 else 0) else (if j = 775 then 0x803bee478c0061b3f5c98ecf9b3de52e35d else 0)) else (if j < 777 then (if j = 776 then 0x803aed737100602555db91905b1df036324 else 0) else (if j = 777 then 0x8039de7742006264a9cf97d18b1dd135b19 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 671 oHint uHint (671+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 671 oHint uHint (671+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 671 oHint uHint (671+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 671 oHint uHint (671+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 671 oHint uHint (671+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 671 oHint uHint (671+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 671 oHint uHint (671+k)) 96 16 := by
  decide +kernel


theorem checked : Rows 671 672 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row671

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
