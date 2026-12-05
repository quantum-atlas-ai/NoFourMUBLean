import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row465

private def oHint (j : Nat) : Nat := (if j < 625 then (if j < 622 then (if j < 620 then (if j = 619 then 0x9376c73108ffe2890ca3d807f76b966ad17 else 0) else (if j < 621 then (if j = 620 then 0x8b37c6f8e9ffdfba689ee38707a772748ea else 0) else (if j = 621 then 0x93f60784fcffe3e9187ed64827739b6a118 else 0))) else (if j < 623 then (if j = 622 then 0x9974c6c0faffe548f4a9c70957cbcf63112 else 0) else (if j < 624 then (if j = 623 then 0x983646f8f9ffe28904c2cd49c7cbc361505 else 0) else (if j = 624 then 0x8f759694f4ffe1596cd8cdc84787ad71104 else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0x9335e668ccffe159fce5c90a480fcc660e3 else 0) else (if j < 627 then (if j = 626 then 0x8f368740c5ffe0aa34afd5c8f7cba26c8e8 else 0) else (if j = 627 then 0x8ef4e6fcdcffe279b0b1cd48b787a870907 else 0))) else (if j < 630 then (if j < 629 then (if j = 628 then 0x9c747744e7ffe4a838d7bb0b07c7fa5d511 else 0) else (if j = 629 then 0x9433f660e0ffe2f958e5beca07cbd669d06 else 0)) else (if j < 632 then (if j = 630 then 0x813c8a54ecf2177898faffc6276f7a70c96 else 0) else (if j = 632 then 0x7cfb6764ccffd40b8112f7c667c37d78c81 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 684 then (if j < 671 then (if j < 537 then (if j = 486 then 0x800018a9afc116651a717e1ca54ad44ced1 else 0) else (if j < 670 then (if j = 537 then 0x803906e5e15319def5c0549474e1faffe2e else 0) else (if j = 670 then 0x803ff8cafaaa906585bf612cd4bad07e1bf else 0))) else (if j < 679 then (if j < 678 then (if j = 671 then 0x803ff7571f891d05ed9b666f35369d75db2 else 0) else (if j = 678 then 0x80003ffcb53d2a35427799d7b5da5a65ab4 else 0)) else (if j < 680 then (if j = 679 then 0x80001d3d054a6756ce6a999875de5b67a9f else 0) else (if j = 680 then 0x8001effccc3b668566999818a5a650696b4 else 0)))) else (if j < 716 then (if j < 713 then (if j = 684 then 0x800b8ffcbf3c67e5de6c8fdaf646386ee88 else 0) else (if j < 715 then (if j = 713 then 0x800a4ffcec4366e4fa6b8f9af6323570a8b else 0) else (if j = 715 then 0x80001fccc240e445ee9a97597536516c2b9 else 0))) else (if j < 718 then (if j < 717 then (if j = 716 then 0x80024ffc8f41a6e62e859759c56a4d6c6a9 else 0) else (if j = 717 then 0x8002fffcb347a7e58a60935a258e4b6daa5 else 0)) else (if j < 723 then (if j = 718 then 0x800bfffce037e5c61a6f8e5bf6063172287 else 0) else (if j = 723 then 0x800ceffcf3396735f2488c9c961a2a7367d else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 465 oHint uHint (465+k)) 304 14 := by
  decide +kernel


theorem checked : Rows 465 466 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row465

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
