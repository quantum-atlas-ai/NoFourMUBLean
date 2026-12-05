import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row535

private def oHint (j : Nat) : Nat := (if j < 568 then (if j < 565 then (if j < 563 then (if j = 562 then 0x4d6727d7ff568ed5da482b27f6723073338 else 0) else (if j < 564 then (if j = 563 then 0x4ae7b7e3ff4a0eb5fa7325e9e6422474f3e else 0) else (if j = 564 then 0x4a6847cfff434fd60a7b276966562670b4a else 0))) else (if j < 566 then (if j = 565 then 0x4b28385fff4d4ed5925c23aa865a2676330 else 0) else (if j < 567 then (if j = 566 then 0x45a7b837ff41cc85e2a41fac56322a7173b else 0) else (if j = 567 then 0x4d267887ff5e8c457a3b2828869e4473f17 else 0)))) else (if j < 571 then (if j < 569 then (if j = 568 then 0x48a798d7ff514bc5666a216c26462a7631f else 0) else (if j < 570 then (if j = 569 then 0x4aa67867ff550b35ca68266a265a3374325 else 0) else (if j = 570 then 0x4ca8d7b3ff485105f6612aaa260e0177b4b else 0))) else (if j < 573 then (if j < 572 then (if j = 571 then 0x4aa7983fff518d35c26425ab7612157932f else 0) else (if j = 572 then 0x4ca73783ff524e9626612f28d6161374b46 else 0)) else (if j < 574 then (if j = 573 then 0x4ea7683bff5d0ef5762d2b29464a1c79f24 else 0) else (if j = 574 then 0x4b27b813ff544ec58e5529a976422474338 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 724 then (if j < 658 then (if j < 631 then (if j < 630 then (if j = 576 then 0x803ff3fea57a1ffcf939c1e4b5e16949aa6 else 0) else (if j = 630 then 0x803ff78c8795f1b70a64707c391c808f978 else 0)) else (if j < 632 then (if j = 631 then 0x803ff9007b773688ddcc713bd8f46e93589 else 0) else (if j = 632 then 0x803ff608a398ec089a92767c88c08b83d95 else 0))) else (if j < 711 then (if j < 710 then (if j = 658 then 0x803ff2ae1c8417effda9be60a5c5da41aaa else 0) else (if j = 710 then 0x803ff79a107a497663ee2d31b8324369e3c else 0)) else (if j < 720 then (if j = 711 then 0x80001c71278ca5a59dcdc7145942124e203 else 0) else (if j = 720 then 0x8000169d038e655942785e5d4915d49424b else 0)))) else (if j < 731 then (if j < 727 then (if j < 726 then (if j = 724 then 0x8000150d08a5e4f97270629d990db494a53 else 0) else (if j = 726 then 0x800014552b99e5ba326f5e1cd90dca9824f else 0)) else (if j < 729 then (if j = 727 then 0x80001851a851a858f23f5e5c2946058f232 else 0) else (if j = 729 then 0x800016216d76e4e9ee675c1c6921e795e43 else 0))) else (if j < 763 then (if j < 738 then (if j = 731 then 0x80015b9a08006b58ba35611af9661a8b62c else 0) else (if j = 738 then 0x8000147dc976a49a7a565f5bf915e396a43 else 0)) else (if j < 764 then (if j = 763 then 0x80001e0d467366c531b4cf12f9420f4aa0a else 0) else (if j < 769 then (if j = 764 then 0x80005ffd4355666491e1d651e9320247e19 else 0) else (if j = 769 then 0x80001e0d2b78240531ebce136932064ba0e else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 535 oHint uHint (535+k)) 240 8 := by
  decide +kernel


theorem checked : Rows 535 536 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240))))

end Row535

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
