import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row400

private def oHint (j : Nat) : Nat := (if j < 691 then (if j < 635 then (if j = 634 then 0x22157885ad90d4625ffeaadadf5508006b1 else 0) else (if j = 635 then 0x25d3483dbc91154283eaa21a1fd8ef006d8 else 0)) else (if j < 696 then (if j = 691 then 0x275377a5d897d2a30fe39f9b7f4d1e006c2 else 0) else (if j < 702 then (if j = 696 then 0x30d096d5f1a0145307c79518effd1106adf else 0) else (if j = 702 then 0x440e9599fdaf5513d39188961ffd2a136f6 else 0))))

private def uHint (j : Nat) : Nat := (if j < 575 then (if j < 506 then (if j < 447 then (if j < 445 then (if j < 444 then (if j = 443 then 0x800019319377a5d75a127165364ab87c9ad else 0) else (if j = 444 then 0x80001955948aa287a1e16d275612bd7d5a4 else 0)) else (if j < 446 then (if j = 445 then 0x800019b9b17de126fa1c73a785cab27c5a8 else 0) else (if j = 446 then 0x800018ed4e84e48826186825c66eb57e9bc else 0))) else (if j < 503 then (if j < 457 then (if j = 447 then 0x80001981c476a237d9ed74e6b5d6ae809a2 else 0) else (if j = 457 then 0x80001885ac89e1a716316d26d5d6c27ddb3 else 0)) else (if j < 504 then (if j = 503 then 0x800018e5466e68b7f2436ca356b2ae7ddc8 else 0) else (if j < 505 then (if j = 504 then 0x80001925876e644856216fe50632a6819ba else 0) else (if j = 505 then 0x800017c95d822707e6436723e686c07f5c8 else 0))))) else (if j < 543 then (if j < 540 then (if j < 537 then (if j = 506 then 0x8000186dae772556be5671a49616ba7d5bf else 0) else (if j = 537 then 0x80001a459c695ef74a6f6ae0a85e247ee1b else 0)) else (if j < 541 then (if j = 540 then 0x80001969b97562a69a4a6ddf0866247ea26 else 0) else (if j = 541 then 0x8000192d456be487be8c6da0d79a3b82a16 else 0))) else (if j < 548 then (if j < 545 then (if j = 543 then 0x80001712204e64a852845227266a5783a49 else 0) else (if j = 545 then 0x80001779ea5a26a7668955e706166b8124a else 0)) else (if j < 552 then (if j = 548 then 0x80001891e559a4b69e9c556775e6717fa52 else 0) else (if j < 557 then (if j = 552 then 0x8000186a064ca2f77a9e50e7a63a6781a4e else 0) else (if j = 557 then 0x80001821eb60a207b27f63a157ae3880a3a else 0)))))) else (if j < 639 then (if j < 631 then (if j < 593 then (if j < 576 then (if j = 575 then 0x800018822c7f96a76a6f9ba6f75dd95f1f2 else 0) else (if j = 576 then 0x8000182a3c84d5f8263b99268795dd5b200 else 0)) else (if j < 630 then (if j = 593 then 0x80380601a8a3001ee68d552cc64acc90d38 else 0) else (if j = 630 then 0x803ff97c9375e01b0a6a8537b5eeae2e58f else 0))) else (if j < 636 then (if j < 632 then (if j = 631 then 0x803ff9f8b169200c2e1d7eb6a6da8b299b4 else 0) else (if j = 632 then 0x803ff7c87d7c5f8d9e2e89f7159ed72ad84 else 0)) else (if j < 637 then (if j = 636 then 0x80001939a47c9d89b9d99f1e87adc886dce else 0) else (if j < 638 then (if j = 637 then 0x800019ad6e8e575a25f5a55da7c1b7871cd else 0) else (if j = 638 then 0x80001969e069e2ca715a9c9d77e1de86dc7 else 0))))) else (if j < 658 then (if j < 641 then (if j < 640 then (if j = 639 then 0x800018fdc665a51a7976991d87f1d5891d0 else 0) else (if j = 640 then 0x80001a117e7cd96b61a4a45c77d9be8a5cc else 0)) else (if j < 642 then (if j = 641 then 0x800019154f865b3a95fd9f5d37d9b38bdd7 else 0) else (if j < 645 then (if j = 642 then 0x800019b151881539d65fa61e975db1885d5 else 0) else (if j = 645 then 0x80001a09a7749a2a01e9a4dde795bf869d2 else 0)))) else (if j < 708 then (if j < 707 then (if j = 658 then 0x8000168dd97d8f1bcaa3a1226769a264240 else 0) else (if j = 707 then 0x800018ad8c8fd8494a35a11ee779bf885cf else 0)) else (if j < 709 then (if j = 708 then 0x8000196d3ba24ab9f2beac9d175d998ade0 else 0) else (if j < 761 then (if j = 709 then 0x80001879369913d9be9ea2de276daa8c1db else 0) else (if j = 761 then 0x803487739078968a24c57e3ff47e365b14d else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 400 oHint uHint (400+k)) 368 15 := by
  decide +kernel


theorem checked : Rows 400 401 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row400

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
