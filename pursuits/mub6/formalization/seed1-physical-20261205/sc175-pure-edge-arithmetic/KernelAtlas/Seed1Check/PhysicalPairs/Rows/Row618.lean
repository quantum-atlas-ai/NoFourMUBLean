import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row618

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 666 then (if j < 664 then (if j < 662 then (if j = 660 then 0x800014c1479ba6f9725055d16af602a2a49 else 0) else (if j = 662 then 0x80001515189ea539ca645250bb0620a2a40 else 0)) else (if j < 665 then (if j = 664 then 0x800015152f9ce5b98e5a54515aea15a1a44 else 0) else (if j = 665 then 0x80001525369e25a9924b55517afa16a063d else 0))) else (if j < 674 then (if j < 668 then (if j = 666 then 0x8000151d459ba4a9a25358512ae614a0e3b else 0) else (if j = 668 then 0x8000148d439e66c98a525450dae217a1e4b else 0)) else (if j < 719 then (if j = 674 then 0x803ffe457348ead4d2015d1aed8d6cac95f else 0) else (if j < 742 then (if j = 719 then 0x803deffe250a25c64dca45a22c555fbad69 else 0) else (if j = 742 then 0x80001a092f51a4698e5e9b54d5f21c8a286 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 618 oHint uHint (618+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 618 oHint uHint (618+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 618 oHint uHint (618+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 618 oHint uHint (618+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 618 oHint uHint (618+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 618 oHint uHint (618+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 618 oHint uHint (618+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 618 oHint uHint (618+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 618 oHint uHint (618+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 618 oHint uHint (618+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 618 oHint uHint (618+k)) 160 5 := by
  decide +kernel


theorem checked : Rows 618 619 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row618

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
