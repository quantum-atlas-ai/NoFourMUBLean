import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row420

private def oHint (j : Nat) : Nat := (if j < 772 then (if j < 768 then (if j < 764 then (if j = 763 then 0x419dd353ff631748edfd6f1eab8e867f8e1 else 0) else (if j < 765 then (if j = 764 then 0x4c5d141fff4c19b935ed76dcfaee947a50d else 0) else (if j = 765 then 0x521df6bbff2adbc859e0841d2a769666540 else 0))) else (if j < 770 then (if j = 768 then 0x3a59c497ff4995b7fa69775b3b9ef15bd14 else 0) else (if j < 771 then (if j = 770 then 0x36d78293ff5854d8da866a5a6bb71c70cd3 else 0) else (if j = 771 then 0x30d7630fff55d43866966f5bcbf70564cde else 0)))) else (if j < 775 then (if j < 773 then (if j = 772 then 0x415b34d3ff411688a2447a9cab3ebb69908 else 0) else (if j < 774 then (if j = 773 then 0x4492a7dbf700569726ee92933aa38724da9 else 0) else (if j = 774 then 0x3bce579be100549677629390dab7e10b5d1 else 0))) else (if j < 776 then (if j = 775 then 0x335bf15fff7a55d94e1d64600c568a8b095 else 0) else (if j < 777 then (if j = 776 then 0x4399541fff4896c9023974db1b42d7708ff else 0) else (if j = 777 then 0x495a86cbff2d1987e615845a9af6d55853e else 0)))))

private def uHint (j : Nat) : Nat := (if j < 634 then (if j < 554 then (if j < 540 then (if j < 538 then (if j = 537 then 0x803ff6bcbcecab46619981d51e925302aac else 0) else (if j < 539 then (if j = 538 then 0x803ff668c7f02c26019f83d54e526a006a5 else 0) else (if j = 539 then 0x803ff69cb3ebec66559e8355de166409690 else 0))) else (if j < 541 then (if j = 540 then 0x803ff5a8fced2c862d9487548e6e6504692 else 0) else (if j < 542 then (if j = 541 then 0x803ff668abf0ac36819883164dfe6f0369c else 0) else (if j = 542 then 0x803fe55cfbf2ad5635838994ee1e7900694 else 0)))) else (if j < 557 then (if j < 555 then (if j = 554 then 0x803cf59d17e82b76fd6e88155e1264006aa else 0) else (if j < 556 then (if j = 555 then 0x803da4cd48e7abe7395b8b94ce2e670069d else 0) else (if j = 556 then 0x803d15ad04ea6bf6d1768995fdae72006a7 else 0))) else (if j < 607 then (if j < 559 then (if j = 557 then 0x803e74b52def6be695878954de327500694 else 0) else (if j = 559 then 0x803dc44945efac16e9718c156dc67e00694 else 0)) else (if j < 633 then (if j = 607 then 0x803ff8ae5847604af9b1abcb8aad2c4a7a3 else 0) else (if j = 633 then 0x8000149b455ea425ce57995ca7de341ab44 else 0))))) else (if j < 692 then (if j < 689 then (if j < 635 then (if j = 634 then 0x8000153b9441a5657a51a11c77824215349 else 0) else (if j < 688 then (if j = 635 then 0x800014c3675026159e529edb57ae441674e else 0) else (if j = 688 then 0x8000156b55572595c2229edb97763a1df43 else 0))) else (if j < 690 then (if j = 689 then 0x80001553435da35626289a9ce79e2823b32 else 0) else (if j < 691 then (if j = 690 then 0x80001436f57d6396263e925c08022628734 else 0) else (if j = 691 then 0x8000141b586064e5d2509adb57ea2e1ab55 else 0)))) else (if j < 696 then (if j < 693 then (if j = 692 then 0x800014e6df7ee1f6a21e935bf80a0e2fb29 else 0) else (if j < 694 then (if j = 693 then 0x800015770669a386621e9a9b97ca1c25b3c else 0) else (if j = 694 then 0x8000153ed678e4c5f22b9b99e7ee1d1f763 else 0))) else (if j < 699 then (if j < 698 then (if j = 696 then 0x8000143b01772535de4398da1806241e761 else 0) else (if j = 698 then 0x800016e2fb50e566062ba4d9f7ca221436e else 0)) else (if j < 702 then (if j = 699 then 0x800015da5f85e495ee4a9d58287a0213b9d else 0) else (if j = 702 then 0x8000157a4798a3b5d24598d7e875ff1df8d else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 420 oHint uHint (420+k)) 352 11 := by
  decide +kernel


theorem checked : Rows 420 421 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row420

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
