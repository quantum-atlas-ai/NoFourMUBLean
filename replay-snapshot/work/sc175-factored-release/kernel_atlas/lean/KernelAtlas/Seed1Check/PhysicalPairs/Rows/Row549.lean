import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row549

private def oHint (j : Nat) : Nat := (if j < 568 then (if j < 565 then (if j < 563 then (if j = 562 then 0x5168b807ff4f4e565a4134e166ce3c6cf6c else 0) else (if j < 564 then (if j = 563 then 0x4f69a7ffff40ce469a6f2fe2d696306df7f else 0) else (if j = 564 then 0x4e6a0803ff398f46a2773162b6ba3069785 else 0))) else (if j < 566 then (if j = 565 then 0x4fa9f88fff450e662a542de326ba346e771 else 0) else (if j < 567 then (if j = 566 then 0x4a69b84bff38cc16969d2b6496923769381 else 0) else (if j = 567 then 0x51a7d8afff58cbd5fe2f3361a6fa516db4b else 0)))) else (if j < 571 then (if j < 569 then (if j = 568 then 0x4d2958f3ff4acb45fe5d2ca446ae3c6d762 else 0) else (if j < 570 then (if j = 569 then 0x4f28487bff4e4ab6625f31e2f6ae406d760 else 0) else (if j = 570 then 0x502aa7e7ff3f90667a6132238676116ff8a else 0))) else (if j < 573 then (if j < 572 then (if j = 571 then 0x4ea98853ff4a8ca6565f2f24166a2771773 else 0) else (if j = 572 then 0x5028f7abff4b0de6a25f37628672216e37d else 0)) else (if j < 574 then (if j = 573 then 0x5268d86bff578e75da26332276ae3072f5c else 0) else (if j = 574 then 0x4e68f83fff4f0e75ee4d31e2f6ba356cb6b else 0)))))

private def uHint (j : Nat) : Nat := (if j < 722 then (if j < 648 then (if j < 582 then (if j < 579 then (if j < 577 then (if j = 576 then 0x803ff47aba78dd0d292bb5dad681d7486e1 else 0) else (if j = 577 then 0x803ff516986b576d4dabb0dc3701e93f2d0 else 0)) else (if j < 580 then (if j = 579 then 0x803ff44ea76e580e2582bcd95695f8442c7 else 0) else (if j < 581 then (if j = 580 then 0x803ff4ea8d63523e59f1b89aa7120a3b2b6 else 0) else (if j = 581 then 0x803ff5129c80d30f052ab29a0699f543ee7 else 0)))) else (if j < 632 then (if j < 583 then (if j = 582 then 0x803ff5e2677b0e8eb19db2da36f6153c2cc else 0) else (if j < 631 then (if j = 583 then 0x803e04fe827a8ccffd87b758e6c213436c2 else 0) else (if j = 631 then 0x803ff9109b73b63895cc67b6b924c18d1bb else 0))) else (if j < 646 then (if j = 632 then 0x803ff608c2952bc8429b70f7c8f0d37b9c3 else 0) else (if j < 647 then (if j = 646 then 0x803ff4ba50885a1d456ead1d86a1e9436d3 else 0) else (if j = 647 then 0x803ff3b6a878174e9d70af1ca6bddc42ee0 else 0))))) else (if j < 658 then (if j < 651 then (if j < 649 then (if j = 648 then 0x803ff37a9870d19fbdbcb6db16cdfb3f2c6 else 0) else (if j < 650 then (if j = 649 then 0x803ab44680844e3ffd78aa9b26d1fd4d2bc else 0) else (if j = 650 then 0x803ff44e4c884faf81a1ae5c96ce013d6d2 else 0))) else (if j < 652 then (if j = 651 then 0x803ff4c23388d22f218cb81a767a19402bf else 0) else (if j < 654 then (if j = 652 then 0x803ff43e4273d4de45febb5b56ca173c2a1 else 0) else (if j = 654 then 0x803b2482468e0eeffd70af5a86920f4c2b4 else 0)))) else (if j < 712 then (if j < 710 then (if j = 658 then 0x803f732a3082161ffd9bb69d961201432b9 else 0) else (if j < 711 then (if j = 710 then 0x803ff78e0f780a66d3d733eb29267257665 else 0) else (if j = 711 then 0x80001c11328de5c591d6c290f9523a51e0f else 0))) else (if j < 720 then (if j = 712 then 0x80001a512c9de5965dddb61289664055a10 else 0) else (if j < 721 then (if j = 720 then 0x800016a10984a5c972894f5509ae4393676 else 0) else (if j = 721 then 0x8000192964556848aa54501479f6688ca5f else 0)))))) else (if j < 735 then (if j < 729 then (if j < 726 then (if j < 724 then (if j = 722 then 0x800018596a5566a92e7b4e13e9e6648ee70 else 0) else (if j < 725 then (if j = 724 then 0x800015010c9d6519ae8453559992249567d else 0) else (if j = 725 then 0x80001629607de6e9625c5354a9c24d90a69 else 0))) else (if j < 727 then (if j = 726 then 0x800014652e8fe60a66835054299a3b9827c else 0) else (if j < 728 then (if j = 727 then 0x800018cdaf41a998f64851d30a06758c262 else 0) else (if j = 728 then 0x800017957569e5b94658525469da5590664 else 0)))) else (if j < 732 then (if j < 730 then (if j = 729 then 0x800016596f6a658a16794f9369c65594a73 else 0) else (if j < 731 then (if j = 730 then 0x80001c6e0d05ed477e1854d28a4a8784658 else 0) else (if j = 731 then 0x8005fbde08006b288e345cd389e27386250 else 0))) else (if j < 733 then (if j = 732 then 0x8000155d7683a469aa7653d479ae3d92279 else 0) else (if j < 734 then (if j = 733 then 0x80001771b451a669766f515329e6648ea70 else 0) else (if j = 734 then 0x80001595b26ce689d65c54d359c65590e6d else 0))))) else (if j < 751 then (if j < 738 then (if j < 736 then (if j = 735 then 0x8000168dcc6a6449724b56d409ce4e8f666 else 0) else (if j < 737 then (if j = 736 then 0x80001a3e09202a285e3656522a267d87e5e else 0) else (if j = 737 then 0x80001495948a63aa4255565499a6309566f else 0))) else (if j < 739 then (if j = 738 then 0x800014c9c56a254a9a6a5492a9b24e95a73 else 0) else (if j < 740 then (if j = 739 then 0x80001751c55967a97a2e561319ea638f65c else 0) else (if j = 740 then 0x8000176a0d44a849523359d209ee6b8c660 else 0)))) else (if j < 765 then (if j < 763 then (if j = 751 then 0x8010effc9a642624ee38b1d4c8561962e34 else 0) else (if j < 764 then (if j = 763 then 0x80001dc5547426c51db9cccfb94e334e211 else 0) else (if j = 764 then 0x80001fbd5156668481e2d50ec93a244be1c else 0))) else (if j < 769 then (if j = 765 then 0x80001fa17b4aa8846dd0d0ced93a2c4d21f else 0) else (if j < 775 then (if j = 769 then 0x80001da93879e42529f0ca90393a2b4fe18 else 0) else (if j = 775 then 0x80001c0d6887660501dbc110694a3d54215 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 549 oHint uHint (549+k)) 224 10 := by
  decide +kernel


theorem checked : Rows 549 550 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224))))

end Row549

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
