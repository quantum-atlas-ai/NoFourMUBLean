import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row628

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 668 then (if j < 644 then (if j < 639 then (if j < 637 then (if j < 636 then (if j = 634 then 0x803ffbc5f551e9e466265f542b727aa7142 else 0) else (if j = 636 then 0x800015915f98e7f86a445552697a579427f else 0)) else (if j < 638 then (if j = 637 then 0x8000160538a4a3b8f643531119966c97670 else 0) else (if j = 638 then 0x8000163d9f8ca7a8e5f15a94093e5a90668 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x800015516f8c2ac8fe2354d339765193e7c else 0) else (if j = 640 then 0x800016494f9922d9ee1a5451a976729865f else 0)) else (if j < 642 then (if j = 641 then 0x800014c8fea2e6c9727f4d5009d2639d27e else 0) else (if j < 643 then (if j = 642 then 0x800015b51d9fa3f8de855150e97e649a27e else 0) else (if j = 643 then 0x80001584d8ac61c9b6934c0f09d2769f674 else 0))))) else (if j < 663 then (if j < 660 then (if j < 659 then (if j = 644 then 0x80001644fda99f291e9a50901982759c672 else 0) else (if j = 659 then 0x80001871ce831ac7da68765e2861e78fa04 else 0)) else (if j < 661 then (if j = 660 then 0x8000187a027b1fa7362d7a1e4885f48fddc else 0) else (if j < 662 then (if j = 661 then 0x80001825d687df36a665779d089e0990ddb else 0) else (if j = 662 then 0x80001955c18e99073a517addd85dfe87dfe else 0)))) else (if j < 665 then (if j < 664 then (if j = 663 then 0x80001851d087d687a2ae74de280ded8f61a else 0) else (if j = 664 then 0x80001919d8859cb7023f7b5dd879fb8c1e7 else 0)) else (if j < 666 then (if j = 665 then 0x80001965f2949d269de77dde18ca11821d5 else 0) else (if j < 667 then (if j = 666 then 0x800018e6048d973726517a9f083dff869f8 else 0) else (if j = 667 then 0x800019361a8b9d5646037e5f58a603851cd else 0)))))) else (if j < 766 then (if j < 709 then (if j < 704 then (if j < 669 then (if j = 668 then 0x8000183a148c5ef6be0e795ef8d200889d1 else 0) else (if j = 669 then 0x80001835dc941b762288771d287a198c1e8 else 0)) else (if j < 707 then (if j = 704 then 0x80340ffc9776a504223c5d1ba99637a25a1 else 0) else (if j < 708 then (if j = 707 then 0x800014cd45a5a608667c535069be5998e80 else 0) else (if j = 708 then 0x8000157d04b1dd298aab4eced9e66b9fe6c else 0)))) else (if j < 763 then (if j < 711 then (if j = 709 then 0x80001414e7aee3e92ed34c0e49fe61a1a83 else 0) else (if j = 711 then 0x80001bb5f03a2287d61b9895a4be8785a77 else 0)) else (if j < 764 then (if j = 763 then 0x80001e9e3102e4c726059fd494aa8187672 else 0) else (if j < 765 then (if j = 764 then 0x800b1e66470062f73e1e97d885a64487651 else 0) else (if j = 765 then 0x800dfe524e006576ca1194d876364286e3f else 0))))) else (if j < 772 then (if j < 769 then (if j < 768 then (if j = 766 then 0x80001a091235e55a36b3aa4df32ef18ee87 else 0) else (if j = 768 then 0x80001bfdf536a238060b9c5574ce8386e69 else 0)) else (if j < 770 then (if j = 769 then 0x80001dce1810a027ea349d95e4527587286 else 0) else (if j < 771 then (if j = 770 then 0x80001c21ec375e087e2d9c1694867088275 else 0) else (if j = 771 then 0x80001a8df9452227fa2d9795351e898466e else 0)))) else (if j < 775 then (if j < 773 then (if j = 772 then 0x80001d16260b2367ca3d9e93d4ce8f84a76 else 0) else (if j = 773 then 0x80001bd1f4351f587a2e9e5594ba7a87669 else 0)) else (if j < 776 then (if j = 775 then 0x80001c16222ea436fa1b9954a51a8584675 else 0) else (if j < 777 then (if j = 776 then 0x80001d6a0c1d9f57e6339fd604a26588275 else 0) else (if j = 777 then 0x80001dae131be2e76608a1d5d4fe5b87268 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 628 oHint uHint (628+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 628 oHint uHint (628+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 628 oHint uHint (628+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 628 oHint uHint (628+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 628 oHint uHint (628+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 628 oHint uHint (628+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 628 oHint uHint (628+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 628 oHint uHint (628+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 628 oHint uHint (628+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 628 oHint uHint (628+k)) 144 11 := by
  decide +kernel


theorem checked : Rows 628 629 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row628

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
