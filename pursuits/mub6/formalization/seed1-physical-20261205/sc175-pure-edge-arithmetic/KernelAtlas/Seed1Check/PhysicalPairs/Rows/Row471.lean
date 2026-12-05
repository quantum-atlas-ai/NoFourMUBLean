import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row471

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x6031c9546f6f268ffd27e51d384cefa2d05 else 0) else (if j = 609 then 0x5e3029a44774a52ffd3be2dda7f5159c910 else 0)) else (if j < 611 then (if j = 610 then 0x5fb2a9a89474239ffd05ec1bc868d7ab4ee else 0) else (if j < 612 then (if j = 611 then 0x5e71f9a87873a3bffd21e9dbd818f9a7cf7 else 0) else (if j = 612 then 0x5df32a145c6fa5dffd11e91c37fce3afcef else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x5db3dab89076228ffccdf0dbc800bab50e9 else 0) else (if j < 615 then (if j = 614 then 0x5c730aa8907ae0bffcdcf25ae7bcdbb28ed else 0) else (if j = 615 then 0x5b724a24a67f60affcd5f3db07fce5a80f6 else 0))) else (if j < 617 then (if j = 616 then 0x5c71a9f47677a51ffceceb5ce7d0f0a1115 else 0) else (if j < 618 then (if j = 617 then 0x587199b0687963bffd1af19c1829049ccf0 else 0) else (if j = 618 then 0x55b47bb0b488192f10f2ffdb7764c3b48d4 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 743 then (if j < 710 then (if j < 553 then (if j = 552 then 0x80348ffd247517952243cfa339218e5097c else 0) else (if j < 672 then (if j = 553 then 0x80338ffd277d14d55e3fcba2f8e59f56978 else 0) else (if j = 672 then 0x803ff631c8b25549d621b92636be247251a else 0))) else (if j < 741 then (if j = 710 then 0x803ff62afca1cc763e9f79ae74b6a67099a else 0) else (if j < 742 then (if j = 741 then 0x80001941649fdad762469461da5d429156d else 0) else (if j = 742 then 0x8000197143955a379e8095a1aa514293d65 else 0)))) else (if j < 755 then (if j < 744 then (if j = 743 then 0x800019b9919ed857d20d97e25a114d8e16c else 0) else (if j < 745 then (if j = 744 then 0x800019ad6496d9e6f67996a1da4d448ed6f else 0) else (if j = 745 then 0x80088ffc1d6be1d5daa4909ea67e0371a56 else 0))) else (if j < 757 then (if j = 755 then 0x8000195d9a95d708b61a966269fd5b92d59 else 0) else (if j < 758 then (if j = 757 then 0x80001945d19d97582de894a319dd648d568 else 0) else (if j = 758 then 0x800019a1719a5747966495a20a614c9095d else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 471 oHint uHint (471+k)) 304 8 := by
  decide +kernel


theorem checked : Rows 471 472 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row471

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
