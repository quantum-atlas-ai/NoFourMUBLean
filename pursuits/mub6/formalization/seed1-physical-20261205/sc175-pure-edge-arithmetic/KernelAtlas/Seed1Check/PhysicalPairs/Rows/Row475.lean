import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row475

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x6bb1592ca462a4fffd43dadc4878eca991c else 0) else (if j = 609 then 0x67afe9707d6b636ffd50da5c682117a2d23 else 0)) else (if j < 611 then (if j = 610 then 0x6bf1f97cc666e26ffd24e0dad890ddb0d07 else 0) else (if j < 612 then (if j = 611 then 0x69316978ad69224ffd39dfdaa84900ad10e else 0) else (if j = 612 then 0x69b289ec9463246ffd2bde5b3830e6b5108 else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x6a331a80c368a16ffceee51ae834c4b9502 else 0) else (if j < 615 then (if j = 614 then 0x67325a64c26f9f8ffcf8e7d9b7f4eab5903 else 0) else (if j = 615 then 0x66b1a9e0d7735f5ffcf7e8d9f830f0ac50d else 0))) else (if j < 617 then (if j = 616 then 0x677139bcaa6ca34ffd0ce11bf808f3a7127 else 0) else (if j < 618 then (if j = 617 then 0x64b13978a16c623ffd39e79b4858ffa2d09 else 0) else (if j = 618 then 0x5ff57b98cb77d92fa8fcffda87acabba4d3 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 710 then (if j = 672 then 0x803ff66de9af5429ae16a461b6367383946 else 0) else (if j < 745 then (if j = 710 then 0x803ff66af6a14a9602c5756f843e9f6b5d5 else 0) else (if j = 745 then 0x8007fffc0c6f2245a6ad87dc86aa1d77660 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 475 oHint uHint (475+k)) 304 4 := by
  decide +kernel


theorem checked : Rows 475 476 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row475

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
