import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row102

private def oHint (j : Nat) : Nat := (if j < 636 then (if j < 391 then (if j < 382 then (if j < 380 then (if j = 379 then 0x4c4ed3d196ffe0838282333967e6e11b233 else 0) else (if j < 381 then (if j = 380 then 0x4a4f33e1beffe08396533378f7aaf120a24 else 0) else (if j = 381 then 0x4ece3431ceffe2d2226430fb478eca24628 else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x528bc375d3ffdd83429d31bde7c2b213a48 else 0) else (if j = 383 then 0x4dcdf3ddf6ffe0d2e24533baa766e02421d else 0)) else (if j < 390 then (if j = 389 then 0x48d1538d90ffdee4a66f3b34c81f1d1ba13 else 0) else (if j = 390 then 0x498f7369a9ffde84c25f3bb617ff1e1ae07 else 0)))) else (if j < 394 then (if j < 392 then (if j = 391 then 0x4a10a3b1d0ffe1f33e4f37b697c70f2360a else 0) else (if j < 393 then (if j = 392 then 0x49d18329acffe0f446653ff3282f3b1f9ea else 0) else (if j = 393 then 0x4910e3d9b1ffe363863b3b3457f736269e1 else 0))) else (if j < 396 then (if j < 395 then (if j = 394 then 0x4e0cd38983ffdf54069a34fa6822ea13e23 else 0) else (if j = 395 then 0x4f8e937d9affe133329e3838881af419615 else 0)) else (if j < 397 then (if j = 396 then 0x4d8e0305caffdc648687393927eaf613a29 else 0) else (if j = 397 then 0x454c337603ffe1a336312efbb76f3018dfa else 0))))) else (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0x56703e1e7f5d82cac1c97df34005ed796dd else 0) else (if j < 638 then (if j = 637 then 0x52ecfd267471001a4e0c753120b60474ef3 else 0) else (if j = 638 then 0x67736f228a48c9ac150d95b05005ad8bea3 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x5b71eea2a747085b216683732005d37e6cd else 0) else (if j = 640 then 0x546eddfa9f62c01b51a67bf0d051f2786f6 else 0)) else (if j < 642 then (if j = 641 then 0x4bac5cde836d0019be3e6bb2b09a146ef11 else 0) else (if j = 642 then 0x4f2bcc7e7a710019ba506fb14102176f6f9 else 0)))) else (if j < 654 then (if j < 644 then (if j = 643 then 0x4da90bb2777c4019367868af619e246d70b else 0) else (if j < 645 then (if j = 644 then 0x4fe84b5a797fc01916886a2e520e276d2f9 else 0) else (if j = 645 then 0x5cb17e568b57036b799489b15005e17e2c5 else 0))) else (if j < 708 then (if j < 707 then (if j = 654 then 0x3695c2b1c6e4a425c24c1b955a41b87abff else 0) else (if j = 707 then 0x52ec7cea5371c01a0e43753170b20d792da else 0)) else (if j < 709 then (if j = 708 then 0x52e67ad6658440191aa56b2cd2662d732dd else 0) else (if j = 709 then 0x4ea8ab6e527e001916ac69efb18e27726f0 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 340 then (if j < 250 then (if j < 204 then (if j < 143 then (if j < 124 then (if j < 114 then (if j = 113 then 0x803ff27b321b66b9aad54ff46341e087a89 else 0) else (if j < 122 then (if j = 114 then 0x803ff1f358232f694e3e52b2a329d18aaa4 else 0) else (if j = 122 then 0x803e540b06006b1a469d50f293b9e18a27e else 0))) else (if j < 140 then (if j < 127 then (if j = 124 then 0x803ff2b7672629ba4a12503302fde6886a8 else 0) else (if j = 127 then 0x803ff3939114a9c8ca564ff2e341ee87298 else 0)) else (if j < 142 then (if j = 140 then 0x800018a6768d183895808a65c7a9cf68220 else 0) else (if j = 142 then 0x800016b63d9d55081e4882248c00ca58a8b else 0)))) else (if j < 187 then (if j < 151 then (if j < 146 then (if j = 143 then 0x800015ce249295695a7980e4cc50b454a9d else 0) else (if j = 146 then 0x8000188a659456f7b5cb8b66a809ca6061b else 0)) else (if j < 166 then (if j = 151 then 0x8000171e05971558be5784640c0cd155a8b else 0) else (if j = 166 then 0x80001abec21d1e570a6e78e5d56dd08ae66 else 0))) else (if j < 197 then (if j < 188 then (if j = 187 then 0x803ffacad02da3b5064d9fcebc8d414731f else 0) else (if j = 188 then 0x803ff9daac34a516422ea6502ba56d45701 else 0)) else (if j < 200 then (if j = 197 then 0x8000151e33a558c8f2267ea45c54af5ea8e else 0) else (if j = 200 then 0x80001575f4991aa96e4a80642c34b75ae95 else 0))))) else (if j < 222 then (if j < 217 then (if j < 205 then (if j = 204 then 0x8000157e098754caea7e81649c94a95269d else 0) else (if j < 215 then (if j = 205 then 0x80001732579250f9423484a4ec10cf5627d else 0) else (if j = 215 then 0x80001b1e7c681b08814a7d1c25f1e5aee2c else 0))) else (if j < 219 then (if j < 218 then (if j = 217 then 0x800019ee645cdef8b190779c0619e8ade39 else 0) else (if j = 218 then 0x80001ada38691be801ad7d9b6649e2ad62a else 0)) else (if j < 220 then (if j = 219 then 0x80001afe56769947c987815bd621e0ab226 else 0) else (if j = 220 then 0x80001bba9a659d57cd15811c75d5e7ad61f else 0)))) else (if j < 228 then (if j < 224 then (if j < 223 then (if j = 222 then 0x80001956bf4a22f8897074dd05cdefad241 else 0) else (if j = 223 then 0x80001aaabd471c89096e75dc55dddcb3642 else 0)) else (if j < 226 then (if j = 224 then 0x80001ad6915817e8e1a0791bc605d6b1a41 else 0) else (if j = 226 then 0x80001aa6e34edcf89d3f791d258de8b1236 else 0))) else (if j < 246 then (if j < 245 then (if j = 228 then 0x80001a6a9655dfb7b98d7b1c45fde5aca35 else 0) else (if j = 245 then 0x80001c8eaf0fde36467379268591b988e70 else 0)) else (if j < 249 then (if j = 246 then 0x80001bdef4065ef62a7a7ce5e535bc8ae77 else 0) else (if j = 249 then 0x80001a4ee7325dd6763d7aa53555cd8be6e else 0)))))) else (if j < 300 then (if j < 292 then (if j < 257 then (if j < 255 then (if j = 250 then 0x80001b4a9b1f20272e4377e4a5a1cd8e664 else 0) else (if j < 256 then (if j = 255 then 0x80001c7e3a2222b6da3574e4d615cd8ca59 else 0) else (if j = 256 then 0x80001d063c201ec66277766695f9bf86e64 else 0))) else (if j < 262 then (if j < 258 then (if j = 257 then 0x80090ffd3c246285ca9079650725b980647 else 0) else (if j = 258 then 0x80001e2e1508221676787725f601c28925d else 0)) else (if j < 263 then (if j = 262 then 0x80001bf2a31b63562a2b7a252551e29024d else 0) else (if j = 263 then 0x80075f86040062a59e7e7ba55681b485653 else 0)))) else (if j < 296 then (if j < 294 then (if j < 293 then (if j = 292 then 0x803ffba1948a24ca507c3669989a2447b21 else 0) else (if j = 293 then 0x80001a1d1b980fe982a0a356ca68b57a6d2 else 0)) else (if j < 295 then (if j = 294 then 0x80001a41629997577e51a196fa48db7f6a7 else 0) else (if j = 295 then 0x80001a1d4f9adbc7961a9f97da08df8469c else 0))) else (if j < 298 then (if j < 297 then (if j = 296 then 0x800019b9909fa04655e89cd879fd0486a76 else 0) else (if j = 297 then 0x800019b98aa45d7725d39d580a44f483a85 else 0)) else (if j < 299 then (if j = 298 then 0x800019954fa014f8ca489e97ba84d07d2ac else 0) else (if j = 299 then 0x800019c55f96cd89c28ca116aa70d0796c4 else 0))))) else (if j < 332 then (if j < 303 then (if j < 301 then (if j = 300 then 0x80001931239dc21c3aeda2967ac0ac722ec else 0) else (if j < 302 then (if j = 301 then 0x80001991659697681e5e9d97da3ce37dea9 else 0) else (if j = 302 then 0x800019dd47914a9a4ac0a2565a60c376adf else 0))) else (if j < 305 then (if j < 304 then (if j = 303 then 0x80001a155f8b95888a72a0571a00df7eab9 else 0) else (if j = 304 then 0x800019a9a294da17ce099d57b9fd0481e8d else 0)) else (if j < 306 then (if j = 305 then 0x800018f95a964dea5e9a9c977a60d8782c9 else 0) else (if j = 306 then 0x8009b851649a401d22d9989909f90b722bd else 0)))) else (if j < 336 then (if j < 334 then (if j < 333 then (if j = 332 then 0x800019f56b9254891a3f9fd72a04e37fab1 else 0) else (if j = 333 then 0x80001955319a4aab12a39f972a64c278ad4 else 0)) else (if j < 335 then (if j = 334 then 0x800019496b9014a996519b97e9f8e97e2b8 else 0) else (if j = 335 then 0x800019815094022c2ad6a1962a4cc5752eb else 0))) else (if j < 338 then (if j < 337 then (if j = 336 then 0x8001c8ad4b9c001cd6e89d172a74d373eda else 0) else (if j = 337 then 0x800019518b961239b6379c97f9f1047fa95 else 0)) else (if j < 339 then (if j = 338 then 0x8037180521629f36f7a55e19272da960bff else 0) else (if j = 339 then 0x8037f93537591d764faf5c196735a462fff else 0))))))) else (if j < 550 then (if j < 522 then (if j < 422 then (if j < 343 then (if j < 341 then (if j = 340 then 0x8036e9256f565b76739c5bd96721a6637ff else 0) else (if j < 342 then (if j = 341 then 0x8037c7310f5de336ffbd5f18e7559f613ff else 0) else (if j = 342 then 0x80376829444e2086ffb45c595759a0613ff else 0))) else (if j < 345 then (if j < 344 then (if j = 343 then 0x803767b97258de76d3a35d987721a6657ff else 0) else (if j = 344 then 0x803779350a5adcb727aa5b1a1725b05ebff else 0)) else (if j < 346 then (if j = 345 then 0x803677e1655c9c974f935cd91715ae61fff else 0) else (if j = 346 then 0x8038392d48531bf6dbac5b195719ac63bff else 0)))) else (if j < 517 then (if j < 514 then (if j < 513 then (if j = 422 then 0x8038d8a8da56e14707ce5bd9c73da95fbff else 0) else (if j = 513 then 0x80001a15ae54a267268b931db6e66b88d93 else 0)) else (if j < 516 then (if j = 514 then 0x80001a6d9b5d1d05572e90dcb6d27189da6 else 0) else (if j = 516 then 0x80001989bf456fa7b1e4915dc6be8789982 else 0))) else (if j < 520 then (if j < 518 then (if j = 517 then 0x80001a3d8751ef36c1ff931cf6928689d92 else 0) else (if j = 518 then 0x80001945da5db0b73d86919de6be7b88591 else 0)) else (if j < 521 then (if j = 520 then 0x803193a7ff84da797d0c8e6ec9895d5e9b2 else 0) else (if j = 521 then 0x8032e39bff855c992cff9030a9d53f589af else 0))))) else (if j < 533 then (if j < 525 then (if j < 523 then (if j = 522 then 0x80336467ff859cd928c98fafc9e53e5c9ac else 0) else (if j < 524 then (if j = 523 then 0x80340397ff819cf92d0a907119f5395c198 else 0) else (if j = 524 then 0x80348383ff911e388ce3903109c9345c5a6 else 0))) else (if j < 531 then (if j < 526 then (if j = 525 then 0x80337397ff87da69251c90eff9e9495c59a else 0) else (if j = 526 then 0x8036c457ff8b5f4848c691320a39195d58f else 0)) else (if j < 532 then (if j = 531 then 0x803ffb0e1c92d1970df94660095e9d8a1ca else 0) else (if j = 532 then 0x803ffc4df98692a68e0c456238fe84931b6 else 0)))) else (if j < 545 then (if j < 535 then (if j < 534 then (if j = 533 then 0x803ffb01e28acf88322e472178caa58c9c1 else 0) else (if j = 534 then 0x803ffc9e0e7fcb171a544261b93aa487dca else 0)) else (if j < 543 then (if j = 535 then 0x803ffd9230928995ca1542e1890ea0925b0 else 0) else (if j = 543 then 0x803ffd79997011576a5740a3a8c6848fdcc else 0))) else (if j < 547 then (if j < 546 then (if j = 545 then 0x803ffd6da376d3b7122743e4b86e699c1af else 0) else (if j = 546 then 0x803ffd65ba8f50f69df83f21491a8e90dd5 else 0)) else (if j < 549 then (if j = 547 then 0x803ffe51fa80cd05aa32412338ea88951b1 else 0) else (if j = 549 then 0x803ffd09e98fcf3699fb45e3486a839ed9c else 0)))))) else (if j < 590 then (if j < 566 then (if j < 553 then (if j < 551 then (if j = 550 then 0x803ffd41dd83c9277e5043a32882a393dad else 0) else (if j < 552 then (if j = 551 then 0x803fff25ec868456425b3da278daa990dc0 else 0) else (if j = 552 then 0x803fff959c6a0ab696853c6458b289929c6 else 0))) else (if j < 564 then (if j < 562 then (if j = 553 then 0x803faffdbd7a0376d66f3ee4f81aa39ada0 else 0) else (if j = 562 then 0x800016bec791d8c84da1541a8921b780700 else 0)) else (if j < 565 then (if j = 564 then 0x8000161eca885b48bda754db590db47e701 else 0) else (if j = 565 then 0x8000163ae7979b6845624edba935b87f301 else 0)))) else (if j < 571 then (if j < 568 then (if j < 567 then (if j = 566 then 0x80001547038ed929318d4fdb2909ae81b10 else 0) else (if j = 567 then 0x800016b7309794a87d554dda293db97ff14 else 0)) else (if j < 569 then (if j = 568 then 0x800015ab3e9e1848693a495b8949b57ef17 else 0) else (if j = 569 then 0x800016170a9795a8c5844eda3921b383f0e else 0))) else (if j < 573 then (if j < 572 then (if j = 571 then 0x800015c2d6a45af805754c5b7941b8826fd else 0) else (if j = 572 then 0x80001606b29b1a27f5bf529ae91db881afb else 0)) else (if j < 574 then (if j = 573 then 0x8000165ee4a81b673d5c4b9b7965bd7f2ff else 0) else (if j = 574 then 0x800015df0a9cda37c5724c5be91dc77d703 else 0))))) else (if j < 673 then (if j < 595 then (if j < 591 then (if j = 590 then 0x800019a17c6067e86601939d66aa728bd92 else 0) else (if j < 594 then (if j = 591 then 0x800018f1d459f139951193de56a67d8a17f else 0) else (if j = 594 then 0x8000193d9552e8a82a3d909db6aa848d181 else 0))) else (if j < 597 then (if j < 596 then (if j = 595 then 0x80001a31445ea0c722de925ca6aa728c99e else 0) else (if j = 596 then 0x800019d59c62e7c60a65911d06ae788b19d else 0)) else (if j < 600 then (if j = 597 then 0x800019698657ee4632508ddce6769a8e18a else 0) else (if j = 600 then 0x80361367ff94de781cf291f24a152159198 else 0)))) else (if j < 679 then (if j < 677 then (if j < 675 then (if j = 673 then 0x8037c69385005e8db17a8991175538f39fd else 0) else (if j = 675 then 0x8039f4237b235b3e89918510270944ffdf4 else 0)) else (if j < 678 then (if j = 677 then 0x803924af7c13599ef9aa868f573144ffdf0 else 0) else (if j = 678 then 0x8035b82736005ffd017e875287553cea60c else 0))) else (if j < 683 then (if j < 682 then (if j = 679 then 0x8039c52f6812db5e8da0841037093cffdfd else 0) else (if j = 682 then 0x8038a2f32a49d87ec5b0815086dd60ffde7 else 0)) else (if j < 685 then (if j = 683 then 0x8037e317204a96cf05b882cfe6f165ffde1 else 0) else (if j = 685 then 0x80389406fc42584eb1c0801086dd5affdf1 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 102 oHint uHint (102+k)) 672 9 := by
  decide +kernel


theorem checked : Rows 102 103 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row102

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
