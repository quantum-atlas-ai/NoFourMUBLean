import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row500

private def oHint (j : Nat) : Nat := (if j = 575 then 0xb2a45921de6f7e3006457e5525df3b4bec5 else 0)

private def uHint (j : Nat) : Nat := (if j < 669 then (if j < 630 then (if j < 531 then (if j < 519 then (if j = 510 then 0x800018516362de0a9a7aa3682531ea5ca47 else 0) else (if j = 519 then 0x803ff78602a38d0b35f2941156bf9048e33 else 0)) else (if j < 551 then (if j = 531 then 0x8000180ab591165a510d7ea769358093574 else 0) else (if j = 551 then 0x80001b0672880ea975687a6a38d9808ed7f else 0))) else (if j < 657 then (if j < 632 then (if j = 630 then 0x800016ea5c8354263b1a676de8ed526ee39 else 0) else (if j = 632 then 0x800013e6719e47aa5f0d66edd9053176a3a else 0)) else (if j < 662 then (if j = 657 then 0x800836d9fca0001f45f38062f835c7911bf else 0) else (if j < 663 then (if j = 662 then 0x8037c76d9ef150555a654ca26ffd8d60d99 else 0) else (if j = 663 then 0x80380619a6ed102596b851a1cffd9d5dd8b else 0))))) else (if j < 730 then (if j < 721 then (if j < 710 then (if j = 669 then 0x8038163592ee93d4cab84f22bffd945ed8a else 0) else (if j = 710 then 0x803ff285c7ab99e5cbdbc09549562da4c96 else 0)) else (if j < 722 then (if j = 721 then 0x80001ade3d412605325da21e24827f63a68 else 0) else (if j < 727 then (if j = 722 then 0x80001a9a503ba4d56278a31e847e7661274 else 0) else (if j = 727 then 0x80001a8e7833a6957651a19e24868363268 else 0)))) else (if j < 733 then (if j < 731 then (if j = 730 then 0x80018d2ae60068646a33af5d244a7d62a5d else 0) else (if j = 731 then 0x80049c82cc0066a5ce3aa75d64fa6f64652 else 0)) else (if j < 736 then (if j = 733 then 0x80001a068138e445a66fa31ee49e6d6166e else 0) else (if j < 743 then (if j = 736 then 0x80001c12d410a654ee49addde472706165d else 0) else (if j = 743 then 0x8036de799d811774d614ffda6689cc6515a else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 500 oHint uHint (500+k)) 272 11 := by
  decide +kernel


theorem checked : Rows 500 501 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row500

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
