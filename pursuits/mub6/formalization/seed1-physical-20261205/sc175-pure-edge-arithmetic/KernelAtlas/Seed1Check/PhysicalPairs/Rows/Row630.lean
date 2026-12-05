import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row630

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 739 then (if j < 727 then (if j < 720 then (if j < 663 then (if j < 643 then (if j = 641 then 0x8000151d20a1e628ee7454d479a227822d0 else 0) else (if j < 662 then (if j = 643 then 0x8000156911a364a92a75545419a635836c3 else 0) else (if j = 662 then 0x80001905e68a9a375a367da25879c46b257 else 0))) else (if j < 707 then (if j = 663 then 0x800018b5ef865807b65e77e23815bc7366f else 0) else (if j < 709 then (if j = 707 then 0x8000153d499de6c892605a1519aa177facb else 0) else (if j = 709 then 0x800014e518a3e649027c54d359c22484ed1 else 0)))) else (if j < 724 then (if j < 721 then (if j = 720 then 0x803ae2a980c25c16ef457060a571be4b3ff else 0) else (if j < 722 then (if j = 721 then 0x803863497bbd1a870b4e6f615581b948fff else 0) else (if j = 722 then 0x803a6291c3b81a972b3d6fe1e59db744fff else 0))) else (if j < 725 then (if j = 724 then 0x803c91c1a8c41c97173f74611569ba473ff else 0) else (if j < 726 then (if j = 725 then 0x803ad0f1dcbedbc79f417722f571b53d7ff else 0) else (if j = 726 then 0x803cf075fcbd1c57cf2f78a3856dbb38fff else 0))))) else (if j < 733 then (if j < 730 then (if j < 728 then (if j = 727 then 0x8039e1121caf1ae7cf3a7724659da9377ff else 0) else (if j < 729 then (if j = 728 then 0x803a51f5f2b798b7b7337423a58db23c3ff else 0) else (if j = 729 then 0x803c10f636b059b803267724f59daf33fff else 0))) else (if j < 731 then (if j = 730 then 0x8038e2762d9e99b78f3673e465d9953bbff else 0) else (if j < 732 then (if j = 731 then 0x803a814ebc86d9a843227867760d822cbff else 0) else (if j = 732 then 0x803d50da20b61a97a73476a3d59da73b3ff else 0)))) else (if j < 736 then (if j < 734 then (if j = 733 then 0x803c70ca5ba899d7f32d762535c1a0353ff else 0) else (if j < 735 then (if j = 734 then 0x803ba00679a71ae843227b6695bd9a333e3 else 0) else (if j = 735 then 0x803d307e91a457587324796765c58e2dfff else 0))) else (if j < 737 then (if j = 736 then 0x803be096c19158e8672678e7d5ed7f2d7ff else 0) else (if j < 738 then (if j = 737 then 0x803df01e71aed87863227b2715919a2dfff else 0) else (if j = 738 then 0x803cb006c897d9689b127c6925e18e2b3d8 else 0)))))) else (if j < 758 then (if j < 752 then (if j < 742 then (if j < 740 then (if j = 739 then 0x803b602697a3186883247c2825a591293ff else 0) else (if j < 741 then (if j = 740 then 0x803c10070784d988b7187d2ad609682afd7 else 0) else (if j = 741 then 0x803ff81f147ca464958879698721e7855bf else 0))) else (if j < 743 then (if j = 742 then 0x803ff7f70b6a634529d2756a1795df7fdc7 else 0) else (if j < 744 then (if j = 743 then 0x803ff85b2381a274ad6f756ad735d7839ce else 0) else (if j = 744 then 0x803ff8d6fd74a40391d96de84761eb939b4 else 0)))) else (if j < 755 then (if j < 753 then (if j = 752 then 0x803ff6ff3d7263066573812cc759d46edca else 0) else (if j < 754 then (if j = 753 then 0x803ff6f3557ce2b6952c826e0735c16b5dc else 0) else (if j = 754 then 0x803ff62b6c732157d1358b2f9725dc5e1bc else 0))) else (if j < 756 then (if j = 755 then 0x803ff6ef596a1ff7457481aec775da645c6 else 0) else (if j < 757 then (if j = 756 then 0x803ff66f5e642117b579862f5779df5edb9 else 0) else (if j = 757 then 0x803ff77b517de1463d37832d5701ea6f5b9 else 0))))) else (if j < 765 then (if j < 761 then (if j < 759 then (if j = 758 then 0x803ff8372172a215359a7aaa8735ff7eda8 else 0) else (if j < 760 then (if j = 759 then 0x803ff7c73b70a0f5f588792d0741f381185 else 0) else (if j = 760 then 0x803ff62371692178054d85b08785b95a5de else 0))) else (if j < 762 then (if j = 761 then 0x803ff6db727ca117490385efe725c8621d2 else 0) else (if j < 764 then (if j = 762 then 0x803ff6377d6cded8614083f1d731d56a587 else 0) else (if j = 764 then 0x80073e5648006387321b9f5cf7695d7f682 else 0)))) else (if j < 778 then (if j < 766 then (if j = 765 then 0x80081ede200065b69e229c1b67f15c82e7c else 0) else (if j < 767 then (if j = 766 then 0x80001a452d46a4a96a849b535512507fed2 else 0) else (if j = 767 then 0x80001a252d4e6688c6779bd3252e52832bd else 0))) else (if j < 781 then (if j < 780 then (if j = 778 then 0x80001a511c486639068b9c9255025f81acb else 0) else (if j = 780 then 0x80001a211d52e7787e799bd3051e5584ab9 else 0)) else (if j < 782 then (if j = 781 then 0x80001a5d124d25791e849e1324fa4983ec9 else 0) else (if j = 782 then 0x80001a35135626b8aa729d13b50e4386ab8 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 630 oHint uHint (630+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 630 oHint uHint (630+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 630 oHint uHint (630+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 630 oHint uHint (630+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 630 oHint uHint (630+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 630 oHint uHint (630+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 630 oHint uHint (630+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 630 oHint uHint (630+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 630 oHint uHint (630+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 630 oHint uHint (630+k)) 144 9 := by
  decide +kernel


theorem checked : Rows 630 631 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row630

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
