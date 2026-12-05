import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row575

private def oHint (j : Nat) : Nat := (if j = 634 then 0x8636f32950ffea772d7b78ae95d8aa463fb else 0)

private def uHint (j : Nat) : Nat := (if j < 687 then (if j < 677 then (if j < 606 then (if j < 602 then (if j < 600 then (if j = 599 then 0x800017ba769212aa11ae75e61951dc88978 else 0) else (if j = 600 then 0x80001642ada11369c5a17566b989d984975 else 0)) else (if j < 604 then (if j = 602 then 0x80001732969251d941f070675941e685584 else 0) else (if j = 604 then 0x800018ee4b90120905e170a5f945d689d95 else 0))) else (if j < 672 then (if j < 631 then (if j = 606 then 0x800017b2369ad77911be74659965cb89990 else 0) else (if j = 631 then 0x8000184212411f2aaa3e592366132e8c587 else 0)) else (if j < 673 then (if j = 672 then 0x800010a7da715c2a75c260a6e8eb40359c5 else 0) else (if j < 675 then (if j = 673 then 0x8000120fb66f5fd9e585612658b7493b1b6 else 0) else (if j = 675 then 0x800010a76198df6a317f5ea6a8df5c3b9a1 else 0))))) else (if j < 681 then (if j < 679 then (if j < 678 then (if j = 677 then 0x800011bb69859c79fdbc61e568eb333a1d2 else 0) else (if j = 678 then 0x800013e32773e179859064e5288741425b3 else 0)) else (if j < 680 then (if j = 679 then 0x80001227198d9f3a09a462a558bb43409b3 else 0) else (if j = 680 then 0x8000146290931e391dd866a428b322415d5 else 0))) else (if j < 683 then (if j < 682 then (if j = 681 then 0x80001242c9ac5f29619e616528d347401b4 else 0) else (if j = 682 then 0x8000107eefb79e9a11965ea5b90b533d9a7 else 0)) else (if j < 685 then (if j = 683 then 0x80001102f3b65bf9a1bc5fa5391f3c3adc7 else 0) else (if j < 686 then (if j = 685 then 0x8000129671b35e59a1c3636468df37425bd else 0) else (if j = 686 then 0x800012adfad820c909a260a498e353441a1 else 0)))))) else (if j < 753 then (if j < 741 then (if j < 716 then (if j < 715 then (if j = 687 then 0x8000112e6bcf1e69a1b25fa4b933493e9af else 0) else (if j = 715 then 0x800015319cc95e184df966e348db1f455cf else 0)) else (if j < 717 then (if j = 716 then 0x800015719ac09ff8d9cc6563b8ab2e495ba else 0) else (if j = 717 then 0x800016bce2d96317eddb66a3789b454a5a5 else 0))) else (if j < 743 then (if j < 742 then (if j = 741 then 0x800019fa479025847586a626c93e554294e else 0) else (if j = 742 then 0x800019d63677a45581d1a465e92a7b4054f else 0)) else (if j < 744 then (if j = 743 then 0x80001a626791a4b4914cab6729365b3c946 else 0) else (if j < 752 then (if j = 744 then 0x80001a8a488564f3cdbea826f922694193a else 0) else (if j = 752 then 0x8000195a607fe4a60581a3a659366e3f159 else 0))))) else (if j < 758 then (if j < 756 then (if j < 754 then (if j = 753 then 0x8000197e8289e5561d1da6e6b93a5c3d15d else 0) else (if j = 754 then 0x800018da9083a3868d53a267193a663d55e else 0)) else (if j < 757 then (if j = 756 then 0x8000192e876da316ad9da266d92e8c39153 else 0) else (if j = 757 then 0x800019ba889023254946a727a946573cd4e else 0))) else (if j < 760 then (if j < 759 then (if j = 758 then 0x800019fe4c85a284e9bea4e6c93a634194c else 0) else (if j = 759 then 0x800019f67f7de2555991a5674936614054a else 0)) else (if j < 761 then (if j = 760 then 0x8000191a8b6f24476958a366392e8239961 else 0) else (if j < 766 then (if j = 761 then 0x8000198eb889a43644eca8a7d9365f38156 else 0) else (if j = 766 then 0x803ff8aa5a0a870f271e84a523b89dcbedd else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 575 oHint uHint (575+k)) 192 16 := by
  decide +kernel


theorem checked : Rows 575 576 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row575

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
