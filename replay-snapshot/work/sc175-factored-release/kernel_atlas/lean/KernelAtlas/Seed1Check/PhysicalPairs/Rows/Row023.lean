import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row023

private def oHint (j : Nat) : Nat := (if j < 424 then (if j < 235 then (if j < 231 then (if j < 229 then (if j < 56 then (if j = 51 then 0xb930f10b8cb046dd599016f9018fff6d9ea else 0) else (if j = 56 then 0xb871b1cfc2b1867bc58e0dbc614bff6dde5 else 0)) else (if j < 230 then (if j = 229 then 0x2424641af776fff251981024fc71d626fce else 0) else (if j = 230 then 0x26a7235302777d1315bb1826eaf5ca26bff else 0))) else (if j < 233 then (if j < 232 then (if j = 231 then 0x24a5330b0f7c7ff2b19712e72bb9cc22bea else 0) else (if j = 232 then 0x2164632f387bfff235870a64cbfdea283ec else 0)) else (if j < 234 then (if j = 233 then 0x2125a35aea79fea2c1c315e3ebc9cd26fff else 0) else (if j = 234 then 0x26e2f2b2b987fff315bb1f642c65bf237cb else 0)))) else (if j < 239 then (if j < 237 then (if j < 236 then (if j = 235 then 0x2024230706843ff2719310e18c71e6297ea else 0) else (if j = 236 then 0x2522b1d6a2913ff371cc25a16c75bf24bd7 else 0)) else (if j < 238 then (if j = 237 then 0x29e0f32abc8dfff2d1921ea0bd2ddd2bb93 else 0) else (if j = 238 then 0x1be263c29b7db56206ab14a2bc9dbe25bff else 0))) else (if j < 241 then (if j < 240 then (if j = 239 then 0x2ae6323ed57ebba3d9f327655a6db92b3ff else 0) else (if j = 240 then 0x2be6e217037f7b53c9d623667a25c32c3ff else 0)) else (if j < 265 then (if j = 241 then 0x2de5b2aea1663334a2c12a25a9ddaa35fff else 0) else (if j < 423 then (if j = 265 then 0x29a5c0aacd8739d4862f23a4ba6dbb317ff else 0) else (if j = 423 then 0x4862c8e6c200607aca597970493c66602d2 else 0)))))) else (if j < 432 then (if j < 428 then (if j < 426 then (if j < 425 then (if j = 424 then 0x4b21d91ab20060dafa487e2e29206e662c8 else 0) else (if j = 425 then 0x4a6318dea70060ead66d77f1193476602be else 0)) else (if j < 427 then (if j = 426 then 0x4220698676005dbbd6667c30091c4164ee6 else 0) else (if j = 427 then 0x3ee099866b005ccc2a6b7c71492029612f7 else 0))) else (if j < 430 then (if j < 429 then (if j = 428 then 0x431eb9ea77005ccc024d846d79183668aeb else 0) else (if j = 429 then 0x47a0e96a75005f7b8a667bef69106266acc else 0)) else (if j < 431 then (if j = 430 then 0x43e0e98666005e8be6677cb0a91046642dc else 0) else (if j = 431 then 0x3e1dea3238005bdcea5285ee88dc0e6cafc else 0)))) else (if j < 436 then (if j < 434 then (if j < 433 then (if j = 432 then 0x3bde6a1a1d005b5cc2887c31b8e81b67ef2 else 0) else (if j = 433 then 0x461bdaa625005c0c825c88ec78c83a73ace else 0)) else (if j < 435 then (if j = 434 then 0x401c5a920a005a7cee7c85af68d01e6bee5 else 0) else (if j = 435 then 0x3d5b4af9d1005a6d827987af988c04722eb else 0))) else (if j < 438 then (if j < 437 then (if j = 436 then 0x3c1b5a8e080a17cd66628bed38c0016f305 else 0) else (if j = 437 then 0x39db6a81ef0ed71d7a7486ae38a00171f07 else 0)) else (if j < 439 then (if j = 438 then 0x3c593ae19d19956dea808dadc83c0175afe else 0) else (if j < 440 then (if j = 439 then 0x4157eb51c00d176dd25895ab284c017d6e4 else 0) else (if j = 440 then 0x461429a1ce3ad5ecba5aa32697b001966bf else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 366 then (if j < 192 then (if j < 133 then (if j < 116 then (if j = 78 then 0x8000159dd279a5c906475c2117d25f8e1f1 else 0) else (if j < 119 then (if j = 116 then 0x800018e98b861518aaa7ad9f69454b755dc else 0) else (if j = 119 then 0x800017e5ab8296998e84aadea9295b7a9d4 else 0))) else (if j < 135 then (if j < 134 then (if j = 133 then 0x8000188d3b5d66d5c7507cf0082a39421af else 0) else (if j = 134 then 0x800019017d6c24359ae87fae781e2f491b3 else 0)) else (if j < 137 then (if j = 135 then 0x800018b58667a36606f97caf181a304a5af else 0) else (if j = 137 then 0x800017cd2b74e8362b027b2e783e40439c1 else 0)))) else (if j < 313 then (if j < 221 then (if j = 192 then 0x800018759763e69592f17feed81633489ac else 0) else (if j < 227 then (if j = 221 then 0x803ff72e968a8de453798ba76ab86d3ab58 else 0) else (if j = 227 then 0x803ffa26e99782144aef92640a648f40b4b else 0))) else (if j < 327 then (if j < 314 then (if j = 313 then 0x8000161e848ccfaef11186e1c9257365278 else 0) else (if j = 314 then 0x8000171287824d2cd9a68ae229315067a78 else 0)) else (if j < 331 then (if j = 327 then 0x80001662158f4ddac28a91a37909446d64e else 0) else (if j = 331 then 0x800017de4283cb0a228295632919346d24f else 0))))) else (if j < 671 then (if j < 421 then (if j < 416 then (if j = 366 then 0x800018a1cd6460790e2b679e78f5bf88a60 else 0) else (if j < 418 then (if j = 416 then 0x800016965e79cbe99af590a498e51c71e60 else 0) else (if j = 418 then 0x800015f68d7b00fd5ea792e3b86d2371e7b else 0))) else (if j < 526 then (if j < 525 then (if j = 421 then 0x8000185e328186d922fea022787d0e76a5b else 0) else (if j = 525 then 0x80001842cd8b9256064d9d9fc9d13857a84 else 0)) else (if j < 600 then (if j = 526 then 0x8000192a9f8d5584fa479ea049ed2a5867b else 0) else (if j = 600 then 0x800018e6739854e5065d99205a292a56a89 else 0)))) else (if j < 763 then (if j < 719 then (if j < 714 then (if j = 671 then 0x8000194e4a4ea8798d41a3a985e9f787d4a else 0) else (if j = 714 then 0x80016ffc2b921d26ee0f82d36bad658fa28 else 0)) else (if j < 723 then (if j = 719 then 0x80001a2cd0d71447e6158c11ac494c8d21d else 0) else (if j = 723 then 0x80005d4401c91ac73e1b87d2ec0d518d220 else 0))) else (if j < 765 then (if j < 764 then (if j = 763 then 0x80001b86a22266190153772b15026894d7b else 0) else (if j = 764 then 0x80039d1ecc0064e8897c76ac554e5490d78 else 0)) else (if j < 768 then (if j = 765 then 0x80092d46c90066281d7b74eac57e588fd8e else 0) else (if j = 768 then 0x800018f25053a5b9b95f7b6835525b95d8c else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 23 oHint uHint (23+k)) 752 8 := by
  decide +kernel


theorem checked : Rows 23 24 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row023

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
