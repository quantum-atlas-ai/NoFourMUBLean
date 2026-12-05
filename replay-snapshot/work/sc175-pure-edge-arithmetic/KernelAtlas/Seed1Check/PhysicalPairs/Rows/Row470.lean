import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row470

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x607149a08a6d65affd0de1dcb7f8fb9c53e else 0) else (if j = 609 then 0x5eafa9dc6473243ffd23dfdd379d2296947 else 0)) else (if j < 611 then (if j = 610 then 0x5f7229fcac73a2bffce8e95ae810e8a4d28 else 0) else (if j < 612 then (if j = 611 then 0x5df169f49273e2dffd03e71b07bd0ca1530 else 0) else (if j = 612 then 0x5db27a64786f64fffcf1e61b77a0f5a892b else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x5cf32b04a976e1affcadee5ab7a4cfae524 else 0) else (if j < 615 then (if j = 614 then 0x5af26ae8a77c5fdffcbbefd9b760f3abd24 else 0) else (if j = 615 then 0x5a31aa64be805fcffcb8f119e7a4fca192d else 0))) else (if j < 617 then (if j = 616 then 0x5c310a309177e41ffcd1e85c477d039a949 else 0) else (if j < 618 then (if j = 617 then 0x587109ec8678e2affd00ed9b97dd1795d26 else 0) else (if j = 618 then 0x52f44bf8c289980f6cc7ffdab730d1ad8fc else 0)))))

private def uHint (j : Nat) : Nat := (if j < 710 then (if j = 672 then 0x803ff631d8b955d9a5f9b224552a796b581 else 0) else (if j < 745 then (if j = 710 then 0x803ff5fedfab8ab672b1776d63d6cc75db2 else 0) else (if j = 745 then 0x800a6ffc146ca185dead93dd85ea1071a73 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 470 oHint uHint (470+k)) 304 9 := by
  decide +kernel


theorem checked : Rows 470 471 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row470

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
