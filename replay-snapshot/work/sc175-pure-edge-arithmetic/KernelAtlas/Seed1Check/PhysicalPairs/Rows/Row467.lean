import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row467

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x64f17a08a25ea51ffd1eda9c87f0e7a5553 else 0) else (if j = 609 then 0x62afca2c8366237ffd30d91cd7a1139e159 else 0)) else (if j < 611 then (if j = 610 then 0x64723a60c463e26ffcfae09aa80cd5ae141 else 0) else (if j < 612 then (if j = 611 then 0x62316a4cae66224ffd0fdf1a97c8fea9545 else 0) else (if j = 612 then 0x60729ad09162e42ffcfadedac7a0ebb113e else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x60734b74c06920fffcbbe59a47a0c2b753b else 0) else (if j < 615 then (if j = 614 then 0x5e325b40c16f9f4ffcc6e7192770ecb3939 else 0) else (if j = 615 then 0x5f718ab0d9715f3ffccce719c7b4f0a9545 else 0))) else (if j < 617 then (if j = 616 then 0x5fb11a88ab6ae33ffce2e09bf780f8a215b else 0) else (if j < 618 then (if j = 617 then 0x5ef0fa34a768620ffd16e3dbe7e0fd9e543 else 0) else (if j = 618 then 0x51760c98bf7e172ffcbafedaa71cabb98ff else 0)))))

private def uHint (j : Nat) : Nat := (if j < 710 then (if j = 672 then 0x803ff58a0abd14b9d1ebb85cd546f06896e else 0) else (if j < 745 then (if j = 710 then 0x803ff5eacbaf88365ae7812c439ae66c1b8 else 0) else (if j = 745 then 0x800a4ffc116be1e5cab498d906223f70a70 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 467 oHint uHint (467+k)) 304 12 := by
  decide +kernel


theorem checked : Rows 467 468 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row467

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
