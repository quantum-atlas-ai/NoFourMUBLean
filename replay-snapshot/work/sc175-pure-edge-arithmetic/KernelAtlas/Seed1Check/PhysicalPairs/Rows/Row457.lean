import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row457

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 560 then (if j < 485 then (if j < 481 then (if j < 479 then (if j < 478 then (if j = 477 then 0x800018a61e5ee3f8c5d08edc87a6097363e else 0) else (if j = 478 then 0x800017523163a8c7e9e8895aa83a1b7323d else 0)) else (if j < 480 then (if j = 479 then 0x8000175a146d651911ce8a5a98061379637 else 0) else (if j = 480 then 0x800016fe1f67e9d8d9b3861a884e2475e33 else 0))) else (if j < 483 then (if j < 482 then (if j = 481 then 0x80001739ec7665a82a0b8899b7fa2877240 else 0) else (if j = 482 then 0x8000179dd967e768b20284dac7ea2876646 else 0)) else (if j < 484 then (if j = 483 then 0x800017764e4c69a89de6875bd83e0274a44 else 0) else (if j = 484 then 0x8000184a0c5824c93de9891c47b60677a47 else 0)))) else (if j < 520 then (if j < 511 then (if j < 486 then (if j = 485 then 0x800015c1e37829b89e0d81582862377aa3e else 0) else (if j = 486 then 0x800017e5df6d6268f612895ac7961a7a247 else 0)) else (if j < 512 then (if j = 511 then 0x800015fa89980f6fd8a86d2a19c14999da1 else 0) else (if j = 512 then 0x8003c5ee808fcf9ffcc7726969794894dbc else 0))) else (if j < 528 then (if j < 521 then (if j = 520 then 0x800017b70185d4fac50371ae2959368f994 else 0) else (if j = 521 then 0x800017caaf89981a9519732ca94d3792d9b else 0)) else (if j < 529 then (if j = 528 then 0x8000198e82755779a56d732d989d5989db3 else 0) else (if j < 556 then (if j = 529 then 0x800018ea76865a598d3475aca8f1438c5b3 else 0) else (if j = 556 then 0x80001809dd56678991ea895956be3a92a15 else 0)))))) else (if j < 593 then (if j < 589 then (if j < 585 then (if j < 575 then (if j = 560 then 0x800017c64c5625f9dd948b18d65e5796205 else 0) else (if j = 575 then 0x803ff751708753bd2a19bbd6c8a25c36e47 else 0)) else (if j < 586 then (if j = 585 then 0x80092512769c4faffcd77127d94582941b3 else 0) else (if j = 586 then 0x8009b5de7398cf7ffcb874a7792d70939c5 else 0))) else (if j < 591 then (if j < 590 then (if j = 589 then 0x8000457277a84daffcae67e9d9e1689c58c else 0) else (if j = 590 then 0x800016265fa252af548a6de8a9ad589c1a3 else 0)) else (if j < 592 then (if j = 591 then 0x800016367298521ff47c722919953a9a1b5 else 0) else (if j = 592 then 0x8001154262a70f6ffcb76be9598d699bd99 else 0)))) else (if j < 658 then (if j < 602 then (if j < 599 then (if j = 593 then 0x800a962a4f9c0ceffce474a779017491dcf else 0) else (if j = 599 then 0x80001a32887f5379cd4d71edb8a94b8e9ad else 0)) else (if j < 637 then (if j = 602 then 0x80001a06847d53c9398471ed78995f8a5b0 else 0) else (if j = 637 then 0x8039d7319ef313c566363f6a4ffd2659dd3 else 0))) else (if j < 671 then (if j < 670 then (if j = 658 then 0x803cc57d3a8f4a8ffe7eadd817fa8d41e41 else 0) else (if j = 670 then 0x803ff4620eac9b83e774bcd9da49ec95c9d else 0)) else (if j < 707 then (if j = 671 then 0x803ff2a9e6a1e3455b5fc1187a89c39fc97 else 0) else (if j < 778 then (if j = 707 then 0x803a361d91f514253e81422a5ffd30579c6 else 0) else (if j = 778 then 0x80383ef1a16857f4b655ffdfb8693658159 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 457 oHint uHint (457+k)) 320 6 := by
  decide +kernel


theorem checked : Rows 457 458 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row457

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
