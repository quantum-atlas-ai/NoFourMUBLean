import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row466

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x5f3159e0816566fffd12e11d77d50296d4c else 0) else (if j = 609 then 0x5d2f8a105e6ce54ffd25df1d97852e91152 else 0)) else (if j < 611 then (if j = 610 then 0x5fb24a4ca868e40ffceee71c47ece49fd3c else 0) else (if j < 612 then (if j = 611 then 0x5db15a348f6aa41ffd06e51be7a90e9c140 else 0) else (if j = 612 then 0x5b729ab07067e62ffcf2e51c377cfca3539 else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x5c337b70a66d228ffcaeec1c577ccaa8d36 else 0) else (if j < 615 then (if j = 614 then 0x5ab27b44a772a0effcbbed1b074cf0a7136 else 0) else (if j = 615 then 0x5b71aab4bf7560dffcbded9b6790f79c542 else 0))) else (if j < 617 then (if j = 616 then 0x5af10a788b6fe52ffcd4e71d075d0b94d58 else 0) else (if j < 618 then (if j = 617 then 0x5970da20856f23dffd09eadc97c11391d3b else 0) else (if j = 618 then 0x4f34dc50b886583f80c1ffdbb6f4c6ac909 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 672 then (if j < 552 then (if j = 548 then 0x80344ffd367bd824da1fd1e1384dd94819d else 0) else (if j < 553 then (if j = 552 then 0x80349ffd287557255638d1e1786de73eda9 else 0) else (if j = 553 then 0x80338ffd2b7c94859234cd21683ded46da3 else 0))) else (if j < 710 then (if j = 672 then 0x803ff5e5dcb5d4fa2e05c12135a2c05416d else 0) else (if j < 745 then (if j = 710 then 0x803ff5fad7abc9369ec47e6c542eea691a3 else 0) else (if j = 745 then 0x8009affc1569a245d6b0985bf62e4460a77 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 466 oHint uHint (466+k)) 304 13 := by
  decide +kernel


theorem checked : Rows 466 467 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row466

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
