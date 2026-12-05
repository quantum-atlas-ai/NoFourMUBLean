import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row210

private def oHint (j : Nat) : Nat := (if j < 502 then (if j < 494 then (if j < 490 then (if j < 488 then (if j = 487 then 0xbb56cffd369558f99095a014340a06d99d9 else 0) else (if j < 489 then (if j = 488 then 0xbbd6bffd4f90d909c87ea992141e11d91c7 else 0) else (if j = 489 then 0xbe16dffd2590d9fa5876a793843debdc1cb else 0))) else (if j < 492 then (if j < 491 then (if j = 490 then 0xbbd7dffd25895bea1086a0936451f9dddce else 0) else (if j = 491 then 0xc217cffd1992da1ab861acd283cdf7dc1d6 else 0)) else (if j < 493 then (if j = 492 then 0xc5971ffd248fd87a6c8fb61183d9fdde1b0 else 0) else (if j = 493 then 0xc0d7cffd24849b3a4498abd20449f8e09af else 0)))) else (if j < 498 then (if j < 496 then (if j < 495 then (if j = 494 then 0xc6984ffcf792590a5caeac13a391f7dfdc7 else 0) else (if j = 495 then 0xc2d91ffd1c9058da00aaa81373720edcdd7 else 0)) else (if j < 497 then (if j = 496 then 0xc0d7fffd228d992964d0a45393e212dedbc else 0) else (if j = 497 then 0xc518affd2a8a196a4c9ab39103a212dedb8 else 0))) else (if j < 500 then (if j < 499 then (if j = 498 then 0xc4d95ffce7869c3afc8faa1373fdd9e2dc8 else 0) else (if j = 499 then 0xc418effcef87db6a44bda4d413f9ebe45be else 0)) else (if j < 501 then (if j = 500 then 0xca5aaffce18c59ab08a6b0132321f6e0dd9 else 0) else (if j = 501 then 0xc419fffcfe821bfa8caaa95293d9f9e31c2 else 0))))) else (if j < 770 then (if j < 764 then (if j < 712 then (if j < 711 then (if j = 502 then 0xca19cffcf08719ca64d4b2128391fee45a9 else 0) else (if j = 711 then 0xbe8987528c637ff6507dec6ed7c25730443 else 0)) else (if j < 763 then (if j = 712 then 0xb846e70af64e7ff6547bd8f5085a3126456 else 0) else (if j = 763 then 0xc4cb180ec356bf270430ffec16c67829c59 else 0))) else (if j < 768 then (if j < 765 then (if j = 764 then 0xc21048e63762baf74086ffe6367e743bc89 else 0) else (if j = 765 then 0xc34fc98adb35bcb74057ffe7e60a9131c95 else 0)) else (if j < 769 then (if j = 768 then 0xc20967aafa503ff70c1df73097365922455 else 0) else (if j = 769 then 0xc4cd882dfb73fea68c99ffe88736663bc44 else 0)))) else (if j < 774 then (if j < 772 then (if j < 771 then (if j = 770 then 0xc38b07f690583ff6d45ef9ae5796402c848 else 0) else (if j = 771 then 0xc18b5712cb50fff6bc83e931078a562c04e else 0)) else (if j < 773 then (if j = 772 then 0xc78cd782d648bff73062fface6ce8328047 else 0) else (if j = 773 then 0xc6cc07e2e548bfd7782cffef870a5022457 else 0))) else (if j < 776 then (if j < 775 then (if j = 774 then 0xc148e77f213ffff7343cecb4e79e381c059 else 0) else (if j = 775 then 0xc5cc7762965d7ff68c7cf12dd70e6e3344b else 0)) else (if j < 777 then (if j = 776 then 0xc60fb85a625ebd474869ffe9f6ba593606f else 0) else (if j = 777 then 0xc4d0690eb64efbf78032ffe986126f33496 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 440 then (if j < 337 then (if j < 303 then (if j < 296 then (if j < 294 then (if j = 225 then 0x80001826478aaa75bd7093e66966694d155 else 0) else (if j < 295 then (if j = 294 then 0x803ff7c5568acb1d5a8cd257f7a26632221 else 0) else (if j = 295 then 0x803ff7a8fa85931db26bd5d8f7c2442da2e else 0))) else (if j < 297 then (if j = 296 then 0x803ff795427d54ac5e85dad737de353122f else 0) else (if j < 301 then (if j = 297 then 0x803ff7a1398ece4d267add56e76e4a2ee3c else 0) else (if j = 301 then 0x803ff5e93c8a4d6e2ac5d017d8065432624 else 0)))) else (if j < 310 then (if j < 304 then (if j = 303 then 0x803ff711687acd7e3a87c8590822622fa27 else 0) else (if j < 309 then (if j = 304 then 0x803ff7b99374495dfa9dd4d697ae582fa44 else 0) else (if j = 309 then 0x803b263bdb4fdd79253564bff5d1ca49e0f else 0))) else (if j < 315 then (if j < 313 then (if j = 310 then 0x803b46f3d552e3984cd95d3ff5f9cc4ca18 else 0) else (if j = 313 then 0x8039761fa85dae59d40184f86529ca4ca2b else 0)) else (if j < 329 then (if j = 315 then 0x8036b4f3c55fa2ad740181f72561dc4e627 else 0) else (if j = 329 then 0x803ff4abe37206bc6da8753fc3ddf139666 else 0))))) else (if j < 366 then (if j < 357 then (if j < 355 then (if j = 337 then 0x803ff6d5748642afbaaad516774a643124d else 0) else (if j < 356 then (if j = 355 then 0x8008a55e97939d8fa8016e669921b7901ad else 0) else (if j = 356 then 0x8003160aa58edc6f58016d27893d97945ab else 0))) else (if j < 358 then (if j = 357 then 0x800015baae965a3f401a6428e99d9f97d8a else 0) else (if j < 360 then (if j = 358 then 0x80059526c188dabffc286c67d91da4941a5 else 0) else (if j = 360 then 0x8000187e9b891689e93a7a68f89d7b8f9ae else 0)))) else (if j < 400 then (if j < 398 then (if j = 366 then 0x800018868486573a313b7ba8488d79931ac else 0) else (if j < 399 then (if j = 398 then 0x800016018e9d2587325c8957d93a385fe56 else 0) else (if j = 399 then 0x8000160dcb8a27a7962c86d7691e456564e else 0))) else (if j < 402 then (if j < 401 then (if j = 400 then 0x80001571c384eba7b22a8656793a5b6424a else 0) else (if j = 401 then 0x80001615ce76aa488a118596d90a5468a48 else 0)) else (if j < 421 then (if j = 402 then 0x800014d9a593e8c7b26088d6595e4063a51 else 0) else (if j = 421 then 0x803cc6e73480c014d3e16c35f39a125569a else 0)))))) else (if j < 519 then (if j < 481 then (if j < 478 then (if j < 442 then (if j = 440 then 0x803ff57db55e9da8a76f5b9d29dd4972f34 else 0) else (if j < 477 then (if j = 442 then 0x800015ae939c181da4ab61e829a5b39997e else 0) else (if j = 477 then 0x800016c55f92e4b7d26a8b9849023a5d25c else 0))) else (if j < 479 then (if j = 478 then 0x800015dd749368174e778b573926445ce5c else 0) else (if j < 480 then (if j = 479 then 0x800015ad7691e5c86a66895729463762654 else 0) else (if j = 480 then 0x8000159d7988aa487e3f8756b9465262a4b else 0)))) else (if j < 484 then (if j < 482 then (if j = 481 then 0x800015dd2aa664e716b78f97c9362e5666b else 0) else (if j < 483 then (if j = 482 then 0x8000162cf496e7980eaf8f1769224056665 else 0) else (if j = 483 then 0x8000158d887e29b876698b96491a4a61e56 else 0))) else (if j < 486 then (if j < 485 then (if j = 484 then 0x8000163d3c88a608ba8a8d9739123a5de5e else 0) else (if j = 485 then 0x800014ad2e9968f826af8d56396e3d5b65d else 0)) else (if j < 514 then (if j = 486 then 0x800016110f9f62d802c991d7a9222556e6e else 0) else (if j = 514 then 0x803ff8d22f536da7559f75d5aa9568aca15 else 0))))) else (if j < 703 then (if j < 639 then (if j < 598 then (if j = 519 then 0x803ffa320f47ef45f1d474953ab177b29f1 else 0) else (if j < 638 then (if j = 598 then 0x803ff8c20b3c2f6855c67e15ba995baf1f4 else 0) else (if j = 638 then 0x800015ceb74ef358f12244ea9ad174879f6 else 0))) else (if j < 658 then (if j = 639 then 0x80001532b1467539413e45aa6add6d89df2 else 0) else (if j < 702 then (if j = 658 then 0x803ff53d006262698f9962d9c9e9268ab10 else 0) else (if j = 702 then 0x800017cd6fd7d5f5d66f41e87ba9637465d else 0)))) else (if j < 746 then (if j < 704 then (if j = 703 then 0x800018e8f1d917864e6c4567cb9d6a75a53 else 0) else (if j < 745 then (if j = 704 then 0x80001934cbe89675a27b41e8fbd5617424f else 0) else (if j = 745 then 0x80001b602fe7d67522ac4368cbd56073a54 else 0))) else (if j < 749 then (if j < 748 then (if j = 746 then 0x80064d1001d3d96496b14de80b7d7072641 else 0) else (if j = 748 then 0x80074cd801cf9984eab751279b058274e3c else 0)) else (if j < 750 then (if j = 749 then 0x8009fee401af5b847eb056e71ad1877323b else 0) else (if j = 750 then 0x800beffc3f7fdee4d2a05c269a699a72e33 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 210 oHint uHint (210+k)) 560 13 := by
  decide +kernel


theorem checked : Rows 210 211 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row210

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
