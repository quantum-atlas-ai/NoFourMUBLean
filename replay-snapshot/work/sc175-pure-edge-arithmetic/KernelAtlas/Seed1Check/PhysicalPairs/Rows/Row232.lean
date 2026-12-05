import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row232

private def oHint (j : Nat) : Nat := (if j < 432 then (if j < 427 then (if j < 425 then (if j < 424 then (if j = 423 then 0x5e70aa94b667278dad39a11f3b3ac67e001 else 0) else (if j = 424 then 0x5aaf9adcb460e59dc956a59e1ababc88001 else 0)) else (if j < 426 then (if j = 425 then 0x546f7b54a85d664df141ad5d4ab29d8c001 else 0) else (if j = 426 then 0x62705a58697467ad497595a0fbeec777001 else 0))) else (if j < 429 then (if j < 428 then (if j = 427 then 0x622feaa02582671d1d8298e2abcebb71c01 else 0) else (if j = 428 then 0x68706a0c3b83a6dd1d8c9222ac32d56c001 else 0)) else (if j < 430 then (if j = 429 then 0x5a2f3afc7e64e67d9576a01edb36af86801 else 0) else (if j < 431 then (if j = 430 then 0x59eebb48397325fd757fa3a09b1aa281001 else 0) else (if j = 431 then 0x63ef5a900d86a5cd09a695e2cbc2c373401 else 0))))) else (if j < 437 then (if j < 434 then (if j < 433 then (if j = 432 then 0x60afca9c137d684d059f92a22c56b074801 else 0) else (if j = 433 then 0x632f6a601a7ca71d19b39221dc62bd72001 else 0)) else (if j < 435 then (if j = 434 then 0x646dfa600188e70c7dc29222fc2aa06ec29 else 0) else (if j < 436 then (if j = 435 then 0x63ecfa900186a69c51d191a29bca9374c3d else 0) else (if j = 436 then 0x6e2f2994019ba61c1dce88a45c86c163c2d else 0)))) else (if j < 439 then (if j < 438 then (if j = 437 then 0x6d30597c0195a7dc51c784a40d12c763c18 else 0) else (if j = 438 then 0x6ead097c01a0267b3df285645c529765c68 else 0)) else (if j < 440 then (if j = 439 then 0x6cadb9980199a5ebdde68863dc5eab67c45 else 0) else (if j < 613 then (if j = 440 then 0x733146d401be695aaa1a7964ce46c856c20 else 0) else (if j = 613 then 0x6a50c746a4dcc01c20fd6ae9c18ed2dc90a else 0))))))

private def uHint (j : Nat) : Nat := (if j < 416 then (if j < 321 then (if j < 302 then (if j < 271 then (if j < 267 then (if j = 266 then 0x80001a6e8387eae37534a52d87f6df48097 else 0) else (if j < 269 then (if j = 267 then 0x80001a96578a6b53055fa62c9822d949897 else 0) else (if j = 269 then 0x800019da508b2764c164a3eb87f2c64e4be else 0))) else (if j < 290 then (if j = 271 then 0x8000195e2e8e69d47184a4aaa82ac94e8b8 else 0) else (if j < 300 then (if j = 290 then 0x80001a162ca026c4e925a7ebb7b6ca4d0bb else 0) else (if j = 300 then 0x8004c6f1f993001bdb119e639819b167201 else 0)))) else (if j < 316 then (if j < 305 then (if j = 302 then 0x8000179a397bc30a9722a4a4b8098566a09 else 0) else (if j < 314 then (if j = 305 then 0x800016a21288c76a7f149ea468359764a10 else 0) else (if j = 314 then 0x80382df5cb649a8625f7ffd67731a282922 else 0))) else (if j < 319 then (if j < 317 then (if j = 316 then 0x8038ce85965e9ee41a5affd657a1997f11e else 0) else (if j = 317 then 0x80388e018c6cd7e4da8effd6e735a082d1a else 0)) else (if j < 320 then (if j = 319 then 0x8038fd5ddf690d97d25effd676e1b287514 else 0) else (if j = 320 then 0x8038fe71ac6057e376deffd5a789a583d0e else 0))))) else (if j < 328 then (if j < 324 then (if j < 322 then (if j = 321 then 0x8039eec5895b5d02ced5ffd5b7e59a80110 else 0) else (if j < 323 then (if j = 322 then 0x8039ae297d6b15d37b13ffd64779a283d0c else 0) else (if j = 323 then 0x8039de299366d564aacaffd70745a681912 else 0))) else (if j < 326 then (if j < 325 then (if j = 324 then 0x80392d4d7a750de5db0effd6f6f9aa8750c else 0) else (if j = 325 then 0x803a6e49c0650de3b753ffd60751b285103 else 0)) else (if j < 327 then (if j = 326 then 0x803b4e89a46494d24f4dffd5d7b1aa83100 else 0) else (if j = 327 then 0x803add7168768ca4db67ffd6c725ac87102 else 0)))) else (if j < 331 then (if j < 329 then (if j = 328 then 0x803abd6da17686861f42ffd736c9b587509 else 0) else (if j < 330 then (if j = 329 then 0x8039abe1e57b810cd5f7ffd7463db58bd1d else 0) else (if j = 330 then 0x8039dc05a581801a4ac8ff57064db48d917 else 0))) else (if j < 336 then (if j < 335 then (if j = 331 then 0x803bce1993694de45b54ffd6f745b083501 else 0) else (if j = 335 then 0x800547ba2285c01b5b099da38815a86760e else 0)) else (if j < 378 then (if j = 336 then 0x8007d6edf895401bd70b98631829c36720b else 0) else (if j = 378 then 0x803ff530fd85a11bfa8b53f057a618a5d14 else 0)))))) else (if j < 504 then (if j < 443 then (if j < 419 then (if j < 417 then (if j = 416 then 0x803b6e0da2690c534ba8ffd56789b1874f7 else 0) else (if j < 418 then (if j = 417 then 0x803b2d59be7841053fb5ffd616e9bf8b0f9 else 0) else (if j = 418 then 0x803aad45b7698777a6f7ffd536fda38bd1c else 0))) else (if j < 420 then (if j = 419 then 0x803b1ce1657a44973b69ffd6c6cdad8a50a else 0) else (if j < 421 then (if j = 420 then 0x803d5e618c6b145442e0ffd377958b8c127 else 0) else (if j = 421 then 0x803dddd5b06c07974ee6ffd31725959192a else 0)))) else (if j < 446 then (if j < 444 then (if j = 443 then 0x80001909478469768e27669927e2c083a0c else 0) else (if j < 445 then (if j = 444 then 0x800019294e986586f5ef6259282eb485610 else 0) else (if j = 445 then 0x800019a5568ea516062f6598280ab083626 else 0))) else (if j < 457 then (if j < 447 then (if j = 446 then 0x800018a90a906767a6295f9a480ab485a11 else 0) else (if j = 447 then 0x800018b57986e60762046659f7f6af86a00 else 0)) else (if j < 503 then (if j = 457 then 0x800018496c94a4a6864165591836ac83a12 else 0) else (if j = 503 then 0x800018a100786c27565b641a67babe83e0c else 0))))) else (if j < 748 then (if j < 532 then (if j < 505 then (if j = 504 then 0x80001839437ce7f8023b63db27ceb0875fe else 0) else (if j < 506 then (if j = 505 then 0x8000176d308869779a55635ac802b7845fd else 0) else (if j = 506 then 0x800018396b8028f6166d699917e6b682210 else 0))) else (if j < 544 then (if j < 541 then (if j = 532 then 0x80001715e16ce607fa4969de68960e86228 else 0) else (if j = 541 then 0x80001799bf5ca517dea161e256765189240 else 0)) else (if j < 658 then (if j = 544 then 0x800017459075673886366e1cf8b6008b221 else 0) else (if j = 658 then 0x800015f14e91df5cedbaa9a2583a9c748bd else 0)))) else (if j < 754 then (if j < 750 then (if j = 748 then 0x800cfffc327a1c769e777fd79a15bf8be17 else 0) else (if j < 753 then (if j = 750 then 0x80100ffcdc475f072a4e7cda59b5d688e06 else 0) else (if j = 753 then 0x800018cd7a6a26b662a99b7006068d5c119 else 0))) else (if j < 758 then (if j < 756 then (if j = 754 then 0x8000182daa6866266ab0993035f68c5dd1c else 0) else (if j = 756 then 0x800018d9a94925c64b119cf1f5ce925e0f5 else 0)) else (if j < 760 then (if j = 758 then 0x800019b547582404fb6e9ab3059e9659d07 else 0) else (if j = 760 then 0x800018b18f54666746c09cf0860e8f5d500 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 232 oHint uHint (232+k)) 544 7 := by
  decide +kernel


theorem checked : Rows 232 233 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row232

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
