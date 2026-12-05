import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row107

private def oHint (j : Nat) : Nat := (if j < 424 then (if j < 235 then (if j < 232 then (if j < 230 then (if j = 229 then 0x2b62c46a5289fff34d9d2bde5ce5f139350 else 0) else (if j < 231 then (if j = 230 then 0x27e5a36a658c7ff389b22ea02bc9d9323a2 else 0) else (if j = 231 then 0x2be3639a6a8ebff39d922ce00c31ec34376 else 0))) else (if j < 233 then (if j = 232 then 0x276383929f8dfff2f98c241e4c3a0438389 else 0) else (if j < 234 then (if j = 233 then 0x26a4537e4e8ebff35dc6319d9c61da36f87 else 0) else (if j = 234 then 0x2ce1531a1f9a3ff3e1bc381dcceddb34b4f else 0)))) else (if j < 239 then (if j < 236 then (if j = 235 then 0x272333526c95fff32da22d1b9cc1fa39f74 else 0) else (if j < 237 then (if j = 236 then 0x2b21a23218a27ff405d33edbdce9d33535e else 0) else (if j = 237 then 0x2ddff36a309dbff38d9f341b3d9dfa3a727 else 0))) else (if j < 265 then (if j < 240 then (if j = 239 then 0x276522024b94fff3ede939df6b65bf30bbe else 0) else (if j = 240 then 0x26e601e27e953ff3d1c432205b11d12f3d3 else 0)) else (if j < 423 then (if j = 265 then 0x2024c02e5d9c7ff4421828dedbfdce2bfe9 else 0) else (if j = 423 then 0x4ae6f81ad500618a4e88707259107561acb else 0))))) else (if j < 432 then (if j < 428 then (if j < 425 then (if j = 424 then 0x4d26184ec50061aa967576b008fc7b666c3 else 0) else (if j < 426 then (if j = 425 then 0x4ce7480abc0061fa4e9f6f33091485616b6 else 0) else (if j = 426 then 0x432528a288005ebb5e9c7271d8e853662e5 else 0))) else (if j < 430 then (if j < 429 then (if j = 428 then 0x42a3a91e85005d8b9a817a2f88ec4469aed else 0) else (if j = 429 then 0x48e5688e8800605b1a9873b108e874672c9 else 0)) else (if j < 431 then (if j = 430 then 0x44e5b8b278005f6b5e9e733258f057656d8 else 0) else (if j = 431 then 0x3d23595249005c7c768d7bb048b41e6cf01 else 0)))) else (if j < 435 then (if j < 433 then (if j = 432 then 0x3b23d9222d005c5c3ac970f358b831696f6 else 0) else (if j < 434 then (if j = 433 then 0x4320c9e22f005c6c2e937f2e08b047736d7 else 0) else (if j = 434 then 0x3d21a9ca11005b1c6ebd797128bc2c6ceee else 0))) else (if j < 438 then (if j < 437 then (if j = 435 then 0x39a0da25d8005aed0abe7c70f8781372af7 else 0) else (if j = 437 then 0x34613999fd0a576d32c079f0c870017171f else 0)) else (if j < 439 then (if j = 438 then 0x351f0a219c17956d8ed07fafe8280175f19 else 0) else (if j = 439 then 0x3a1d7a99c10c172d929e89acf840017c2fe else 0))))))

private def uHint (j : Nat) : Nat := (if j < 592 then (if j < 341 then (if j < 327 then (if j < 133 then (if j < 119 then (if j = 116 then 0x800018e18b8014c91eabc71c587931845b7 else 0) else (if j = 119 then 0x800017c9ab7c565a1a85c49b686142899b0 else 0)) else (if j < 227 then (if j = 133 then 0x800018d15f5a25d5ff298eec76fa195f598 else 0) else (if j < 314 then (if j = 227 then 0x803ffa2ee7a380d3c2f7ac9f18c0885cb2c else 0) else (if j = 314 then 0x8000171e7a820bac95dc9f1ec7c9537d25f else 0)))) else (if j < 338 then (if j < 331 then (if j = 327 then 0x80001652148e0bdb06a4a4e007d53980a40 else 0) else (if j = 331 then 0x800017ce3f83096a569ba7dff7f52d7f63e else 0)) else (if j < 339 then (if j = 338 then 0x80001912156e2725fe0772a2238eb390642 else 0) else (if j < 340 then (if j = 339 then 0x80001a822562a5e4b63072620306d28f24f else 0) else (if j = 340 then 0x80001a5a5460a43552076d62d32ecd90649 else 0))))) else (if j < 346 then (if j < 343 then (if j < 342 then (if j = 341 then 0x8000185e016429c62a3c7461939eb38fe43 else 0) else (if j = 342 then 0x8000193e2b4f671682416da1c38ec291649 else 0)) else (if j < 344 then (if j = 343 then 0x800018924b5d64e6623e6e2273a2aa90a50 else 0) else (if j < 345 then (if j = 344 then 0x80001a12035fe3e68e2170216392ba92a48 else 0) else (if j = 345 then 0x8000187e4f6523e731fa6ca263eaa093243 else 0)))) else (if j < 525 then (if j < 416 then (if j = 346 then 0x800019fa295161d6865e6ce1938eb491e5b else 0) else (if j < 418 then (if j = 416 then 0x8000168a59794a79d708a3a167c11283e50 else 0) else (if j = 418 then 0x800145fe7e7c001d56c09ee117a1218026f else 0))) else (if j < 526 then (if j = 525 then 0x80001826ea8592c63e3eb69da8a1496663f else 0) else (if j < 584 then (if j = 526 then 0x800018f2bd8855f54a36b6de18cd3a66e39 else 0) else (if j = 584 then 0x8036bc01c184c01c2a1df99ae571a691525 else 0)))))) else (if j < 764 then (if j < 711 then (if j < 658 then (if j < 600 then (if j = 592 then 0x8037bd21937b48d7d6b2ffda75dd928e11f else 0) else (if j = 600 then 0x800018b695925565464cb21dc8fd3a66648 else 0)) else (if j < 670 then (if j = 658 then 0x803dacd9466a2088fd97ffe144d9538cd2d else 0) else (if j < 671 then (if j = 670 then 0x800019ee2b6b6008e973b0aa1641b48254c else 0) else (if j = 671 then 0x8000195a4453e839c123ae69e61dcf87932 else 0)))) else (if j < 719 then (if j < 712 then (if j = 711 then 0x80001869e468673999889022a4067aa3990 else 0) else (if j < 714 then (if j = 712 then 0x80001695ab862929f18b9660943a6fa4194 else 0) else (if j = 714 then 0x80001fcc757e1ce762048fd13a099ba1603 else 0))) else (if j < 723 then (if j = 719 then 0x80001a90f2bf554836108dd1cb0d8896603 else 0) else (if j < 763 then (if j = 723 then 0x80001d783db11b178e169191ea698c9c1fd else 0) else (if j = 763 then 0x80001b46a023a6c96d3c86e7033a8ca7981 else 0))))) else (if j < 771 then (if j < 768 then (if j < 765 then (if j = 764 then 0x80030cf2cb006588e96782a883c674a2d83 else 0) else (if j = 765 then 0x80095d0ed0006688696b7d278452709d59e else 0)) else (if j < 769 then (if j = 768 then 0x800018b64e54e67a25458de4c3767ea8584 else 0) else (if j < 770 then (if j = 769 then 0x80001a322248645955978be4e41a6da2d86 else 0) else (if j = 770 then 0x800018a61261e409e18890a3b41665a5586 else 0)))) else (if j < 774 then (if j < 772 then (if j = 771 then 0x80001712136ee6e9e9889062441a79a518d else 0) else (if j < 773 then (if j = 772 then 0x800019be8e3165d9e96b87e5c3868ba8d7a else 0) else (if j = 773 then 0x8000188e6d50e3fa615a8da5439e71a997a else 0))) else (if j < 775 then (if j = 774 then 0x800016e6356e260a7d5f91e313ea6da7986 else 0) else (if j < 776 then (if j = 775 then 0x800018fa4653a67945788ae403e284a3190 else 0) else (if j = 776 then 0x80001a36793c6339ad6d8926b3ce6ca4d81 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 107 oHint uHint (107+k)) 672 4 := by
  decide +kernel


theorem checked : Rows 107 108 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row107

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
