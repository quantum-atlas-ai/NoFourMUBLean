import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row092

private def oHint (j : Nat) : Nat := (if j < 636 then (if j < 391 then (if j < 382 then (if j < 380 then (if j = 379 then 0x544bd35db9ffe12252be26bcc657181e252 else 0) else (if j < 381 then (if j = 380 then 0x510c3379deffe1427e87267c46172d23641 else 0) else (if j = 381 then 0x580af3c5f5ffe320c6a925bf35f6f727643 else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x5e89c339fef9ddb23ad72a3ff636d81ca60 else 0) else (if j = 383 then 0x55cae37e17ffe141ba7f277e25df1527237 else 0)) else (if j < 390 then (if j = 389 then 0x4e8e32f9a5ffdff3c2a82cf836a75b1ba35 else 0) else (if j = 390 then 0x4eccd301beffdfa3f6852d78e67f6c1be20 else 0)))) else (if j < 394 then (if j < 392 then (if j = 391 then 0x518d030deaffe2b21e992abad6473a23e2c else 0) else (if j < 393 then (if j = 392 then 0x4fce1269bcffe2136eaa31f746cb731d20a else 0) else (if j = 393 then 0x4d8e237dc1ffe4c2ae622cf7768f80265f7 else 0))) else (if j < 396 then (if j < 395 then (if j = 394 then 0x550a9339a2ffe0430ac127bcd69f3516e3a else 0) else (if j = 395 then 0x57cba2f9b6ffe20212df2bbbe6ab271b233 else 0)) else (if j < 397 then (if j = 396 then 0x554af275e6ffdcf38ac52b7c66732d15a4b else 0) else (if j = 397 then 0x4b09532e27ffe2d21a541f7e45ff781a619 else 0))))) else (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0x53abbcae80688519ee01716e10062b83b03 else 0) else (if j < 638 then (if j = 637 then 0x4e29ec4e8a7580c9c22e6a2d80063c7ef2b else 0) else (if j = 638 then 0x5f6e8d7a835909eaf17d836c1005f8936cf else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x57ed5d1a9658893a45b776adb0061589af1 else 0) else (if j = 640 then 0x516b0cbaa46bc21a75df702c60062c83b21 else 0)) else (if j < 642 then (if j = 641 then 0x49292c069872c1294a5262ae50064779b47 else 0) else (if j = 642 then 0x4a691bda94760019526464edd02a4a7933c else 0)))) else (if j < 707 then (if j < 644 then (if j = 643 then 0x4a66eb42947ec018f67c612c20be4d77347 else 0) else (if j < 645 then (if j = 644 then 0x4d267afe91824018e288636b612e4d76f32 else 0) else (if j = 645 then 0x56ecbcce8f64453a65df78ace0062186af7 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x4da94c1e6b7640998e6269ae40064480f14 else 0) else (if j = 708 then 0x4fe4ba927f858018eaa3656a519e4b7b314 else 0)) else (if j < 710 then (if j = 709 then 0x4a663afa737fc018cab0616ce0c65079b30 else 0) else (if j = 710 then 0x42a3682aba8a40167f84542d513a5a6db6c else 0))))))

private def uHint (j : Nat) : Nat := (if j < 201 then (if j < 146 then (if j < 127 then (if j < 118 then (if j < 116 then (if j = 115 then 0x803d45773f4b5e17fe414a753006b892666 else 0) else (if j < 117 then (if j = 116 then 0x803f45d788375ec6868346b62006b791e67 else 0) else (if j = 117 then 0x803eb41342441d38da8b4cb57006b492659 else 0))) else (if j < 119 then (if j = 118 then 0x803ff5175b22dec816cf49362046b49224d else 0) else (if j < 120 then (if j = 119 then 0x803fc3f7873ce2e7ce534db4b006a892e6c else 0) else (if j = 120 then 0x803e2587894122b7f9d54af44006af9327a else 0)))) else (if j < 142 then (if j < 139 then (if j = 127 then 0x803ff3f36e1e6828c6554ff3e06aa194258 else 0) else (if j < 140 then (if j = 139 then 0x800017e24083dae95db385e735be5b719e3 else 0) else (if j = 140 then 0x8000187e708919090979882785d63e701f1 else 0))) else (if j < 143 then (if j = 142 then 0x800017be5c9595373a3885e9188da859e29 else 0) else (if j < 144 then (if j = 143 then 0x800016ea448a15687669842938dd9456e36 else 0) else (if j = 144 then 0x800018be5d83164895e088a8561e45641fa else 0))))) else (if j < 162 then (if j < 151 then (if j < 147 then (if j = 146 then 0x8000184e5d9217c81dc68868563a3e67dea else 0) else (if j < 148 then (if j = 147 then 0x8000180a118bdc58c9c888e6e5ee6170dcb else 0) else (if j = 148 then 0x800017fa3a8c9ca819c588e7e5f64a705d3 else 0))) else (if j < 157 then (if j = 151 then 0x8000180a2b8f5567d64b87e868b1a957a29 else 0) else (if j < 158 then (if j = 157 then 0x800015fa4648e2685ae45b2a73928ca35ee else 0) else (if j = 158 then 0x800014de4c5aa4990e8d5baa23529aa05fc else 0)))) else (if j < 197 then (if j < 163 then (if j = 162 then 0x80001532645a63484ea65baa835e8ca0a00 else 0) else (if j < 196 then (if j = 163 then 0x8000158e275ba467facb5ee9839684a11fc else 0) else (if j = 196 then 0x8000172e879a1158561383e998e99e5961e else 0))) else (if j < 199 then (if j = 197 then 0x80001646559d58b80213826908d9925f227 else 0) else (if j < 200 then (if j = 199 then 0x80001592548fd6d9a232816979357e5ba2b else 0) else (if j = 200 then 0x800016921a905a68823b842858e58f5d231 else 0)))))) else (if j < 523 then (if j < 251 then (if j < 221 then (if j < 204 then (if j = 201 then 0x800017467d819299123d856a38c19856a24 else 0) else (if j < 205 then (if j = 204 then 0x8000168e2b7f14c9fa71842909358854e36 else 0) else (if j = 205 then 0x8000180e758c51784a2a87a998ada95621e else 0))) else (if j < 222 then (if j = 221 then 0x8000194ebb5aa1b83d5980e0f38a66b6dc6 else 0) else (if j < 227 then (if j = 222 then 0x800019a6cb4ae458a12f7ee1536271ba5b9 else 0) else (if j = 227 then 0x80001b82d460d9386517896063a64fbc9a8 else 0)))) else (if j < 292 then (if j < 259 then (if j = 251 then 0x8000174f55395d671a527de722e21aa163b else 0) else (if j < 264 then (if j = 259 then 0x80001bae7731e0a5726875e9d3562f9622c else 0) else (if j = 264 then 0x80001bba7834df24ee9078e9d35e169aa25 else 0))) else (if j < 520 then (if j = 292 then 0x803ffc498f93602a70762e2258e2046674d else 0) else (if j < 522 then (if j = 520 then 0x803123a3ff8519596d208af197c5ef5e96d else 0) else (if j = 522 then 0x8032744fff85db9918e48bb2c7eddf5cd64 else 0))))) else (if j < 588 then (if j < 526 then (if j < 524 then (if j = 523 then 0x80335383ff829ba91d1f8c3447e9e35b94b else 0) else (if j < 525 then (if j = 524 then 0x8033d377ff911cc880fd8bf417c1db5c55c else 0) else (if j = 525 then 0x8032b387ff88992911318c7347e1f05bd4f else 0))) else (if j < 569 then (if j = 526 then 0x8035b433ff8c5da840e38c75b7edd75c13b else 0) else (if j < 587 then (if j = 569 then 0x80001636fa955668e181529b87ddfc8c2d4 else 0) else (if j = 587 then 0x8008a64e457623bffc1290e4c576c780550 else 0)))) else (if j < 600 then (if j < 592 then (if j = 588 then 0x800016f63954326e040e91e5a4034583d0b else 0) else (if j < 593 then (if j = 592 then 0x80001829ad6a2a3a15758ea374173488531 else 0) else (if j = 593 then 0x8000178a1969afbd141c92a434971187121 else 0))) else (if j < 682 then (if j < 678 then (if j = 600 then 0x8035335bff951ce8090f8cb5a7ddd859149 else 0) else (if j = 678 then 0x8038483f28005f1d9d6f8d96855598f919b else 0)) else (if j < 685 then (if j = 682 then 0x803902bf1456578eeda7875674e9d4ffd75 else 0) else (if j = 685 then 0x8038a416cc50976ebdc0869674fdc9ffd7e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 92 oHint uHint (92+k)) 688 3 := by
  decide +kernel


theorem checked : Rows 92 93 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row092

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
