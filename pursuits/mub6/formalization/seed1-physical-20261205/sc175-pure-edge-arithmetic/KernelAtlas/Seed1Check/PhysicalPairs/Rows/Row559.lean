import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row559

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x38d64059b7a6bb15167c812c39a9e3006ec else 0) else (if j = 600 then 0x42d6c005e9a8b735867c856ba989da102b6 else 0)) else (if j < 602 then (if j = 601 then 0x3d12d1756fabfb94aa7876ea2a1e25006d8 else 0) else (if j = 602 then 0x4191c0a1abb3bc54525e7da6eaba1e006d1 else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x49cf915156b9fcd4d24970659b3266006b3 else 0) else (if j = 604 then 0x3f90b2f543ab7c7366897227cad622006e7 else 0)) else (if j < 606 then (if j = 605 then 0x448fb1116fb8fc643a6c7567aace4d006b1 else 0) else (if j < 607 then (if j = 606 then 0x4190b1954bb2fc840e8e736a0abe23006c2 else 0) else (if j = 607 then 0x4e8bd38120b7fd638a4366228bfe94006af else 0)))))

private def uHint (j : Nat) : Nat := (if j < 765 then (if j < 711 then (if j < 645 then (if j < 639 then (if j = 575 then 0x80001a69d2931784fe8f7c5b796d8e71eab else 0) else (if j = 639 then 0x803b363d2265d9784fff5a0ea5ba3e8c3ce else 0)) else (if j < 658 then (if j = 645 then 0x8039c7153b6cd537bbff5c0f75ce3b89bc0 else 0) else (if j = 658 then 0x800016b1a99d8a7ca65f921a799d7161eb2 else 0))) else (if j < 751 then (if j < 712 then (if j = 711 then 0x80001a0d7a9369a6c56043aff78a5a8c984 else 0) else (if j = 712 then 0x8000188572a32a77715242eed77a608e98e else 0)) else (if j < 763 then (if j = 751 then 0x80001fa8c2602b5555c64d6e480a3f8119c else 0) else (if j < 764 then (if j = 763 then 0x80001ae9c779aac6bd343d70d78a5c8ed84 else 0) else (if j = 764 then 0x80001d19d5542916017b43f0d7ca4488d88 else 0))))) else (if j < 771 then (if j < 769 then (if j < 768 then (if j = 765 then 0x80001c861f48ebc649453df097be558cd88 else 0) else (if j = 768 then 0x800018f1b893aa9795263befe766649218d else 0)) else (if j < 770 then (if j = 769 then 0x80001bd5857a6676419b493017ca4486d87 else 0) else (if j = 770 then 0x800019f1908de6473583462ef7b24b8a995 else 0))) else (if j < 775 then (if j < 772 then (if j = 771 then 0x80001851b7966947696441ee778e638f58e else 0) else (if j = 772 then 0x80001929eb7b691785643faeb792639018f else 0)) else (if j < 776 then (if j = 775 then 0x800019e1c08c29c66957412fe7a25e8dd7f else 0) else (if j < 777 then (if j = 776 then 0x80001a45c7812666ed7a456f67be468b591 else 0) else (if j = 777 then 0x800019a2028229573d2340f0579a4d8f189 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 559 oHint uHint (559+k)) 208 16 := by
  decide +kernel


theorem checked : Rows 559 560 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row559

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
