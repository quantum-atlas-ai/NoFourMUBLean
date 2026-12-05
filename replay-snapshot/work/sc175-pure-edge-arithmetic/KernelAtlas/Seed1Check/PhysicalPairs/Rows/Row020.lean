import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row020

private def oHint (j : Nat) : Nat := (if j < 265 then (if j < 233 then (if j < 56 then (if j < 52 then (if j < 51 then (if j = 46 then 0xb1ae93d79caa0b0969a424791007c0849fa else 0) else (if j = 51 then 0xb230a1277ca78e2ba1b62af6d007ea6f632 else 0)) else (if j < 54 then (if j = 52 then 0xb82f90b754b10c4ca5b32db6b00fff71e08 else 0) else (if j = 54 then 0xb6ae91a76db20bbb9da72df7c007d87d1f2 else 0))) else (if j < 230 then (if j < 229 then (if j = 56 then 0xb0b0821f97a8ce2a45b024f91007da71e2a else 0) else (if j = 229 then 0x2fe104d24d7d3ff3c99d16a07cee103e350 else 0)) else (if j < 231 then (if j = 230 then 0x2ba383f2577ffff3fdb217e2abf5fe37394 else 0) else (if j < 232 then (if j = 231 then 0x306164225a827ff41d9018a23c660c39367 else 0) else (if j = 232 then 0x2be1940a90813ff3818d0fa09c6e1f3db7a else 0))))) else (if j < 237 then (if j < 235 then (if j < 234 then (if j = 233 then 0x2aa273f645823ff3d1c51a601c75fe3bb83 else 0) else (if j = 234 then 0x319fa39a1a8d7ff455b722600cf9fe38f4f else 0)) else (if j < 236 then (if j = 235 then 0x2b6173c26588fff3a9a1171dfcd6173f371 else 0) else (if j = 236 then 0x2f5ff2ba1295fff471ce285e2cf1f53935f else 0))) else (if j < 239 then (if j < 238 then (if j = 237 then 0x32de73d63190bff405991fdd3d9a163ef2c else 0) else (if j = 238 then 0x121ed39e2186fe11d689005e2f25ee277c3 else 0)) else (if j < 240 then (if j = 239 then 0x2b2312a63c893ff455e422221b95e734fae else 0) else (if j < 241 then (if j = 240 then 0x2aa3a29667893ff445c11be30b65f6343b7 else 0) else (if j = 241 then 0x1ce30242366cfca432b11122fc21ca2dfff else 0)))))) else (if j < 431 then (if j < 426 then (if j < 424 then (if j < 423 then (if j = 265 then 0x2362a112588f3ff48e0614e12c49ec32fc9 else 0) else (if j = 423 then 0x4564f87ac0005f7aca8761b2d8848e62706 else 0)) else (if j < 425 then (if j = 424 then 0x482408b6b0005feb0670683088709367efb else 0) else (if j = 425 then 0x47e54872a700601ac69a60f378849f61ef1 else 0))) else (if j < 428 then (if j < 427 then (if j = 426 then 0x3d22c9126d005c6bf29b6132d8406a68327 else 0) else (if j = 427 then 0x3962e9225d005b6c52a160f42830516573b else 0)) else (if j < 429 then (if j = 428 then 0x3d20e98e68005b3c427d6ab05840576cb2c else 0) else (if j < 430 then (if j = 429 then 0x43a338fe71005e6b929463f1d84c8c68b06 else 0) else (if j = 430 then 0x3fa329265c005d7bfa9663b328386e67719 else 0))))) else (if j < 436 then (if j < 433 then (if j < 432 then (if j = 431 then 0x372019de22005a2d3e836b3157e02f71b45 else 0) else (if j = 432 then 0x34e0e9aa0c0059cceac55e34c7e8476c33f else 0)) else (if j < 434 then (if j = 433 then 0x3ede0a5214005a7cbe8d6eaf47f85b76714 else 0) else (if j < 435 then (if j = 434 then 0x389e8a3df30058ed2ab468b297e0416fb32 else 0) else (if j = 435 then 0x34dd4ab5b30058cdd2b06b3287842577b3d else 0)))) else (if j < 438 then (if j < 437 then (if j = 436 then 0x2edd3a65e50494ee32a36e7147b00174b6a else 0) else (if j = 437 then 0x2b5d6a45cd0853fe46bf66f297800177b73 else 0)) else (if j < 439 then (if j = 438 then 0x2e1abac16916525ebac76fb1d710017c767 else 0) else (if j < 440 then (if j = 439 then 0x34594b3d920a54be9a917a6e97400183b44 else 0) else (if j = 440 then 0x38965959d13a936cd68c856ab7180196b1a else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 416 then (if j < 314 then (if j < 192 then (if j < 133 then (if j < 116 then (if j = 78 then 0x80001545e37be4a90e545ca177566a8d202 else 0) else (if j = 116 then 0x800018cd958394b8b2b0a721d7c16d75e0b else 0)) else (if j < 134 then (if j = 133 then 0x800018754460a6e5a747762f16a25f4c5ed else 0) else (if j < 137 then (if j = 134 then 0x800018ed846de42592e379edb6a650531eb else 0) else (if j = 137 then 0x800017bd367668261afb75ada6ca624ddf7 else 0)))) else (if j < 220 then (if j < 215 then (if j = 192 then 0x800018599d66a69582eb79ee06a25651de6 else 0) else (if j = 215 then 0x803ff9de5ba4c4a47f287c2787dccf4ef95 else 0)) else (if j < 227 then (if j = 220 then 0x803ffade72a9c8f2a2ed7c6737a4c953b97 else 0) else (if j < 228 then (if j = 227 then 0x803ff9faed9c01d40afa8124e83cd251783 else 0) else (if j = 228 then 0x803ff9225b908dc32b6c79a867f8ba51f91 else 0))))) else (if j < 344 then (if j < 331 then (if j < 327 then (if j = 314 then 0x800016c68c7f4b8d45bf8123c74d72762a1 else 0) else (if j = 327 then 0x80001612208b4cbb469487e4f74d5d7a67d else 0)) else (if j < 338 then (if j = 331 then 0x800017924b800a4a928a8ae4c769517927c else 0) else (if j < 343 then (if j = 338 then 0x800019462b6ae6c5c60754a5b2fef587a86 else 0) else (if j = 343 then 0x800018be6558245632444ee62316ed87e96 else 0)))) else (if j < 363 then (if j < 345 then (if j = 344 then 0x80001a4a185ba3466a235165030afa8a28b else 0) else (if j < 347 then (if j = 345 then 0x800018b26960a34705fb4d660352e48ae87 else 0) else (if j = 347 then 0x800019428433e0f8a62855630452cb8aa72 else 0))) else (if j < 366 then (if j = 363 then 0x8000161e2a626459163951dfd7121291ea1 else 0) else (if j < 378 then (if j = 366 then 0x800017a9f05f61194e4255607759fd9128f else 0) else (if j = 378 then 0x80001685f05be5a8c67257a00751fb8e2a0 else 0)))))) else (if j < 764 then (if j < 632 then (if j < 525 then (if j < 418 then (if j = 416 then 0x8000164666764b3a1ef886e63735367de8d else 0) else (if j = 418 then 0x800095a29278c01dceb288e56725347c69c else 0)) else (if j < 526 then (if j = 525 then 0x800017dedd8892f64a489a6088995e5fa8a else 0) else (if j < 600 then (if j = 526 then 0x800018caaa8a56354a429a60f8b95360e83 else 0) else (if j = 600 then 0x800018828094d5b552589520c8e95560290 else 0)))) else (if j < 711 then (if j < 671 then (if j = 632 then 0x803b13f1a8677e157e8654a27317ff81dc2 else 0) else (if j = 671 then 0x800018da4351e7f9ad5697ac654dfd84578 else 0)) else (if j < 712 then (if j = 711 then 0x800018b603626769557f7ea653ce819edb4 else 0) else (if j < 763 then (if j = 712 then 0x800016e1c7812909ad8483e4340e759f1bd else 0) else (if j = 763 then 0x80001bb2bd1b67591d31766ad2ea99a319d else 0))))) else (if j < 771 then (if j < 768 then (if j < 765 then (if j = 764 then 0x8004ecf6d70065d89d69756b23be799c5a2 else 0) else (if j = 765 then 0x800a9d22d50066d8296c7429a44274995b1 else 0)) else (if j < 769 then (if j = 768 then 0x8000191a674e66c9d93c7c68833289a39a7 else 0) else (if j < 770 then (if j = 769 then 0x80001a7a4041a49919907b2883da779d9a9 else 0) else (if j = 770 then 0x800018ee2a5ca419a5837ee743de6f9fdad else 0)))) else (if j < 774 then (if j < 772 then (if j = 771 then 0x8000176e2c692709a1827e65d3e680a05b3 else 0) else (if j < 773 then (if j = 772 then 0x80001a32a429a6399d6476e9733e97a419b else 0) else (if j = 773 then 0x800018ea804b242a1d567be8e35e7ea49a0 else 0))) else (if j < 775 then (if j = 774 then 0x8000173e4869660a395a81a653ba74a35a9 else 0) else (if j < 776 then (if j = 775 then 0x80001956624d26d8f96e7a6793a68c9edb0 else 0) else (if j = 776 then 0x80001a8a8e36239969677aa9e39277a059d else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 20 oHint uHint (20+k)) 752 11 := by
  decide +kernel


theorem checked : Rows 20 21 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row020

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
