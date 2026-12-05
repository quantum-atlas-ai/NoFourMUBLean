import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row189

private def oHint (j : Nat) : Nat := (if j < 755 then (if j < 744 then (if j < 742 then (if j = 741 then 0x5c54a7874a8d1932ce6268a423194a863ff else 0) else (if j < 743 then (if j = 742 then 0x6353479f218cd962629d5e64c33d5e85fff else 0) else (if j = 743 then 0x5ed3978b4a909982b65265e462ed4c89fff else 0))) else (if j < 753 then (if j < 752 then (if j = 744 then 0x5ed397e7358b98f20a986364133959853ff else 0) else (if j = 752 then 0x629396f743921a73125361e5830d4c87bff else 0)) else (if j < 754 then (if j = 753 then 0x61d396c76094db837e0c636562f9438abff else 0) else (if j = 754 then 0x6513260763999ac3b2266226d2d545883ff else 0)))) else (if j < 759 then (if j < 757 then (if j < 756 then (if j = 755 then 0x699226eb2a985982de735a26c2e95c88bff else 0) else (if j = 756 then 0x6952265742999af2f2605c67a2d14e883ff else 0)) else (if j < 758 then (if j = 757 then 0x609386d35c9559033e4267e5d2b54388bff else 0) else (if j = 758 then 0x61138787318f1772969b646532f958843ff else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x6492872b3a92d892a685622692c54c873ff else 0) else (if j = 760 then 0x6992264754999c237e1c5a26f2f54f8abff else 0)) else (if j < 762 then (if j = 761 then 0x6552963b799b1c13c9e261e6b2bd3f8c3ff else 0) else (if j = 762 then 0x6e11659f6b9cda842a11576882c95389bff else 0)))))

private def uHint (j : Nat) : Nat := (if j < 330 then (if j < 269 then (if j < 252 then (if j < 244 then (if j < 242 then (if j < 202 then (if j = 195 then 0x803ff3eaacc99859754e7ee2b191c693769 else 0) else (if j = 202 then 0x803ff41a89e890ea592a81e38151c791b65 else 0)) else (if j < 243 then (if j = 242 then 0x80001ed0856162a59eada796f4fa4585e57 else 0) else (if j = 243 then 0x80001c7d316221d71645a655c59a3888a4b else 0))) else (if j < 246 then (if j < 245 then (if j = 244 then 0x80001c3cfc6ae3668e6fa356e5424684a5e else 0) else (if j = 245 then 0x80001f6cc54a61064294a794b572428ae4c else 0)) else (if j < 247 then (if j = 246 then 0x80001ca14a5322570a5ba154c5a6488925a else 0) else (if j < 250 then (if j = 247 then 0x80001c691963a476c247a215b57e4c86e56 else 0) else (if j = 250 then 0x80001d1912516377ce37a5d3e5be438a651 else 0))))) else (if j < 262 then (if j < 255 then (if j < 254 then (if j = 252 then 0x80001dc0955de527525aa8d545524587253 else 0) else (if j = 254 then 0x80001f902156a4d69aa9a7d5a4fe4f86260 else 0)) else (if j < 259 then (if j = 255 then 0x80001fa86949e5971265a913d56e4c8ae4c else 0) else (if j < 261 then (if j = 259 then 0x80001e94db5824654687a31615725d82250 else 0) else (if j = 261 then 0x80001f90e141a2e68263a6d345ae4a8d645 else 0)))) else (if j < 266 then (if j < 264 then (if j = 262 then 0x80001c854952a5c7561c9f9426025c8564f else 0) else (if j = 264 then 0x80001c3dda3fe705b637a15445fa717ca55 else 0)) else (if j < 267 then (if j = 266 then 0x803ff592d9b31a393d02782321d1b790389 else 0) else (if j < 268 then (if j = 267 then 0x803ff556c0ae59a93d457724b1799d99f7e else 0) else (if j = 268 then 0x803ff4c6b0d0148a05147ae4d131a697f7c else 0)))))) else (if j < 306 then (if j < 287 then (if j < 281 then (if j < 271 then (if j = 269 then 0x803ff5e28abe554a31227e63f1a1a98f780 else 0) else (if j = 271 then 0x803ff43e73bdd9ea3d567f23c1559b9af74 else 0)) else (if j < 285 then (if j = 281 then 0x800014f134a71f2962a25a1ed779e7d4999 else 0) else (if j < 286 then (if j = 285 then 0x8000168db79d2a94d253689f5749d0c95a7 else 0) else (if j = 286 then 0x803ff35aa2f4d28af8cf7ea40105b498376 else 0)))) else (if j < 289 then (if j < 288 then (if j = 287 then 0x803ff46a4bdbd2db1d3581a4a1199e9876f else 0) else (if j = 288 then 0x803ff3dea2dd17ea5cdc80624185c08ff80 else 0)) else (if j < 290 then (if j = 289 then 0x803ff4d670f8ce5b3cc583238151ba8e378 else 0) else (if j < 292 then (if j = 290 then 0x803ff5f671d1127b20de7da541398e9478d else 0) else (if j = 292 then 0x803a3ffd9a6dd6681940e79e986973495c2 else 0))))) else (if j < 315 then (if j < 312 then (if j < 310 then (if j = 306 then 0x802db692037c801e3ade8fe225094fa727c else 0) else (if j = 310 then 0x80001569f39864f722366a608731c4d0582 else 0)) else (if j < 313 then (if j = 312 then 0x80001515c3a566a72e2c65a0a761c3d1981 else 0) else (if j < 314 then (if j = 313 then 0x800b649a6f8d62bffc0f6b1f7781f6be58c else 0) else (if j = 314 then 0x8004e4ea6b8c26af000168e0a7c1f4c0d6b else 0)))) else (if j < 318 then (if j < 317 then (if j = 315 then 0x800fc48a8488e07ffc366f202791f6b3999 else 0) else (if j = 317 then 0x800014da3e95aa6d7c2e65e0380dffc5d4f else 0)) else (if j < 324 then (if j = 318 then 0x8007945e668ee83f0c0169a087edf9bed64 else 0) else (if j < 329 then (if j = 324 then 0x8000147a3b952a1cac8467a0b83601c2542 else 0) else (if j = 329 then 0x800a44ea758b671ed0016be0f7ddf5b8175 else 0))))))) else (if j < 613 then (if j < 485 then (if j < 478 then (if j < 415 then (if j < 402 then (if j = 330 then 0x8000140e5d9569ce242465617845f9c5d34 else 0) else (if j = 402 then 0x8035f4f57b969a86d3946dd4e57a1462fff else 0)) else (if j < 440 then (if j = 415 then 0x800015ca6452e7697a075367646a5ba4639 else 0) else (if j = 440 then 0x803ff671ccd09a84369f9ba0517998d424a else 0))) else (if j < 482 then (if j < 481 then (if j = 478 then 0x803625ed5393dbe687876b54d5920d65fff else 0) else (if j = 481 then 0x803665bd39a499a6838f6bd595760665bff else 0)) else (if j < 483 then (if j = 482 then 0x8036263cff931cc74b8e6d153595fd66fff else 0) else (if j < 484 then (if j = 483 then 0x803645956f7a5d17bb8a6e53c5d215617ff else 0) else (if j = 484 then 0x8035d5e93b855ae7eb946e5465c20c623ff else 0))))) else (if j < 597 then (if j < 584 then (if j < 517 then (if j = 485 then 0x8036551530979be76f9a6fd5557a0263fff else 0) else (if j = 517 then 0x8000186d5a8c9fb57f0085d6b7aa0363705 else 0)) else (if j < 592 then (if j = 584 then 0x8000158985aecb0d724e8056279a0968f08 else 0) else (if j < 594 then (if j = 592 then 0x8000169d35a5d3986b377d5527ee125ef31 else 0) else (if j = 594 then 0x800017412a9554b6ebab7dd4874a1062358 else 0)))) else (if j < 610 then (if j < 609 then (if j = 597 then 0x800017793f925c6557807ed4e7820f61f43 else 0) else (if j = 609 then 0x800019c20b732068a58a9d61681d758ddc1 else 0)) else (if j < 611 then (if j = 610 then 0x8000190251891937e1bf985fc8718088de0 else 0) else (if j < 612 then (if j = 611 then 0x8000196a427b9b885da69ae0b8357d8c1cd else 0) else (if j = 612 then 0x800018e6288fd8791d9297df0875778d5e6 else 0)))))) else (if j < 642 then (if j < 637 then (if j < 615 then (if j < 614 then (if j = 613 then 0x8000192253a2d2d8698f97dd889d7489604 else 0) else (if j = 614 then 0x800019d25e9513a8458d9b5e784d778adf3 else 0)) else (if j < 616 then (if j = 615 then 0x80001a16698718d759919ca0382d77885e3 else 0) else (if j < 636 then (if j = 616 then 0x800019e631811db8655e9c213825688cdd6 else 0) else (if j = 636 then 0x800018b28074e5569d887f2427b98c9ade1 else 0)))) else (if j < 639 then (if j < 638 then (if j = 637 then 0x8000192264802227197080e3e81597975ca else 0) else (if j = 638 then 0x800018fe976829b76d187ba2a7a9b89c9d9 else 0)) else (if j < 640 then (if j = 639 then 0x8000187a7e63aae7b13e79a28799b5a21d3 else 0) else (if j < 641 then (if j = 640 then 0x80001966537164a865307d22a805c49c9af else 0) else (if j = 641 then 0x8000187e4177a4d7d9807ca337e9a79f9bf else 0))))) else (if j < 720 then (if j < 644 then (if j < 643 then (if j = 642 then 0x800019125077a076c5d9822527c983999ce else 0) else (if j = 643 then 0x8000191a2580a037dd9c8063b829a39a9b0 else 0)) else (if j < 645 then (if j = 644 then 0x800019863f815c06b1f285e5b8057e94dc0 else 0) else (if j < 707 then (if j = 645 then 0x800019827d6d6326b59480e497c595971d7 else 0) else (if j = 707 then 0x800018367a83220629c47fe567e576971e3 else 0)))) else (if j < 726 then (if j < 724 then (if j = 720 then 0x803ff78ad758de29bd9bc61506f52086ea4 else 0) else (if j = 724 then 0x803ff632c2711e4a3984cad616751e89a98 else 0)) else (if j < 737 then (if j = 726 then 0x803ff52b0c5b9e9b0d98cb96e6c9147f6a5 else 0) else (if j < 751 then (if j = 737 then 0x803ff64b4e55dcab2d3dce16a65d1c87696 else 0) else (if j = 751 then 0x8031ddbc017bf0b56a37651ac9073d74569 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 189 oHint uHint (189+k)) 592 2 := by
  decide +kernel


theorem checked : Rows 189 190 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row189

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
