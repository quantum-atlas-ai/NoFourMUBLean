import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row433

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 577 then (if j < 495 then (if j < 489 then (if j < 487 then (if j < 452 then (if j = 449 then 0x803d9fe9436c63d20253ffe23245d27c590 else 0) else (if j = 452 then 0x803dbf753b5fecf4617effe002e5bc7f59a else 0)) else (if j < 488 then (if j = 487 then 0x800018f99b9161972a026ba275f6718a21a else 0) else (if j = 488 then 0x80001979fd79dfe6fa0577e2e576618ba0d else 0))) else (if j < 493 then (if j < 491 then (if j = 489 then 0x80001a299c7961d7b5ee71a26606538be18 else 0) else (if j = 491 then 0x800019918d7ba63761e96fe0965e668a21a else 0)) else (if j < 494 then (if j = 493 then 0x80001965e3696077da23772175b24d8f21d else 0) else (if j = 494 then 0x800019156481659712366be0566a6589a2e else 0)))) else (if j < 524 then (if j < 520 then (if j < 499 then (if j = 495 then 0x800018099787a557222e6b9ff63e778ae26 else 0) else (if j = 499 then 0x80001871617fa3e83a3b699fd6665a8ea36 else 0)) else (if j < 521 then (if j = 520 then 0x80001526c25721d90e3c4f23a692208f28b else 0) else (if j = 521 then 0x8000157e7c5aa368ee4a5162d6aa1d90287 else 0))) else (if j < 537 then (if j < 527 then (if j = 524 then 0x800016826f61e447923f52a44616418b282 else 0) else (if j = 527 then 0x800016ce3c596378426250e2d67e308e289 else 0)) else (if j < 575 then (if j = 537 then 0x80001ade1b9551147ea99161c981255e2a3 else 0) else (if j < 576 then (if j = 575 then 0x803ff5adcf784d3ba32b4cf2258e93a4529 else 0) else (if j = 576 then 0x803ff5b1d0848ccb6f0c4ff065daa79b137 else 0)))))) else (if j < 626 then (if j < 605 then (if j < 601 then (if j < 599 then (if j = 577 then 0x803ff655a274073ca75c4bafb6129ea252f else 0) else (if j = 599 then 0x8000181e3356e0f7a2724f63664e3e8c28c else 0)) else (if j < 603 then (if j = 601 then 0x800018761453a496d67d4f2396025989e8a else 0) else (if j = 603 then 0x80001802124e6417429f4e22d62e478ae9e else 0))) else (if j < 618 then (if j < 606 then (if j = 605 then 0x80001866165aa695e67c51a415a66787e8c else 0) else (if j = 606 then 0x800018f9f364a3f63a6855e3f5c25e87e7f else 0)) else (if j < 620 then (if j = 618 then 0x803ffb385c8b21cc9d6785b5c59ac631da4 else 0) else (if j < 621 then (if j = 620 then 0x8036580a3aec0ea751667ad34ffd206a616 else 0) else (if j = 621 then 0x8036589a2ce7d28715347b533ffd1b6921d else 0))))) else (if j < 667 then (if j < 647 then (if j < 627 then (if j = 626 then 0x803667f9f4e910784d5d7c138ffd2269210 else 0) else (if j = 627 then 0x8035e7b5f1ef8eb96d2779d39ffd3264e1a else 0)) else (if j < 658 then (if j = 647 then 0x803ff5b58783cb3c5b324eee8676a69813b else 0) else (if j = 658 then 0x803ff57d2789030d37d4522e468eba99113 else 0))) else (if j < 670 then (if j < 668 then (if j = 667 then 0x800019999d7716d9ba45b09997395992636 else 0) else (if j = 668 then 0x800018818b7e99ea6e22ab584789539823b else 0)) else (if j < 762 then (if j = 670 then 0x800019cd8c8c15d78692b61ae7b54d8ae18 else 0) else (if j < 779 then (if j = 762 then 0x803ff41edd9edf06ca039cb362bd8c82e18 else 0) else (if j = 779 then 0x8035c733ad76d549e8dd78bff4cdfa5c583 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 433 oHint uHint (433+k)) 336 14 := by
  decide +kernel


theorem checked : Rows 433 434 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row433

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
