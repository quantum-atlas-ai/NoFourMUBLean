import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row473

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x6e30f9b8b754e48ffd4bd2dcc830e2af938 else 0) else (if j = 609 then 0x6a2f79d4975f22dffd55d39cb7e110a793d else 0)) else (if j < 611 then (if j = 610 then 0x6e719a0cd859222ffd2ad7db484cd5b6d26 else 0) else (if j < 612 then (if j = 611 then 0x6b70d9f4c35ce1effd3ad7daf808fbb1d2a else 0) else (if j = 612 then 0x6af21a7ca85763dffd2ad65b77ece3bad23 else 0)))) else (if j < 615 then (if j < 614 then (if j = 613 then 0x6bb2cb1cd55c60cffcefdbdb57ecc2bf11f else 0) else (if j = 614 then 0x6871cae0d764defffcf6df1a07bcecb9d1e else 0)) else (if j < 616 then (if j = 615 then 0x69710a54ed66dedffcfedf5a87f4efb092a else 0) else (if j < 617 then (if j = 616 then 0x69b0ba30c060628ffd14d8dc77c4f0abd41 else 0) else (if j = 617 then 0x68f099dcbc5de1bffd45dd9c281cf2a852b else 0)))))

private def uHint (j : Nat) : Nat := (if j < 710 then (if j < 672 then (if j = 519 then 0x80001a764c97d7e3f63e8be029617e7163c else 0) else (if j = 672 then 0x803ff65a00b31319c204ac1c2526ec81553 else 0)) else (if j < 745 then (if j = 710 then 0x803ff646dea807d602f77faea38ac2641de else 0) else (if j = 745 then 0x80087ffc016fa275a6b48e1956524e77660 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 473 oHint uHint (473+k)) 304 6 := by
  decide +kernel


theorem checked : Rows 473 474 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row473

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
