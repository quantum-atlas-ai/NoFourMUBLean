import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row109

private def oHint (j : Nat) : Nat := (if j < 425 then (if j < 237 then (if j < 233 then (if j < 231 then (if j < 230 then (if j = 229 then 0x1f65034f117cbff22da527e1fd15a9193d8 else 0) else (if j = 230 then 0x25a7a29b147c3c0335cd32a36b5da01dbff else 0)) else (if j < 232 then (if j = 231 then 0x1fe6320f33813ff289a92a642c359d153ff else 0) else (if j = 232 then 0x1d25025356813ff2159322618c91bf1abf9 else 0))) else (if j < 235 then (if j < 234 then (if j = 233 then 0x1ea6029afa7fbe02d1d330604c5da11c7ff else 0) else (if j = 234 then 0x2263a1cad18dbff2f9cc36e10cf59216fd8 else 0)) else (if j < 236 then (if j = 235 then 0x1ba482371a8a7ff2619e295dfd25bc1bff1 else 0) else (if j = 236 then 0x212320f2b4973ff36ddc3d1dfd119618bdf else 0)))) else (if j < 241 then (if j < 239 then (if j < 238 then (if j = 237 then 0x25a16266d0947ff2ad9e349dddcdb61ef98 else 0) else (if j = 238 then 0x18e272cea383b5321ec52a5f9d359f1a3ff else 0)) else (if j < 240 then (if j = 239 then 0x2a66a18ee5827a9406064021dac59323fff else 0) else (if j = 240 then 0x2c67716b1682ba13f9ea3c630a659e25fff else 0))) else (if j < 423 then (if j < 265 then (if j = 241 then 0x2e6601f6ae693274e6d23da2ba1192307ff else 0) else (if j = 265 then 0x2be61006db893884d6443a619a8da32cff6 else 0)) else (if j < 424 then (if j = 423 then 0x49e348bec800616a7a6185b029bc4f5caa6 else 0) else (if j = 424 then 0x4ca298eaba00619aae53892e299c58622a1 else 0))))) else (if j < 433 then (if j < 429 then (if j < 427 then (if j < 426 then (if j = 425 then 0x4ba388b2ac0061ca8e76843109ac5d5d292 else 0) else (if j = 426 then 0x4461195281005eeb6e6d89af99b82960ab7 else 0)) else (if j < 428 then (if j = 427 then 0x4161495679005e0bb6728ab0a9c4125d2c3 else 0) else (if j = 428 then 0x451f99be84005deb9654912ce9b022646be else 0))) else (if j < 431 then (if j < 430 then (if j = 429 then 0x496199327f00606b3270882f499c4b626a1 else 0) else (if j = 430 then 0x45e1995272005f7b827189b049a82e602ad else 0)) else (if j < 432 then (if j = 431 then 0x419f09ee4c021d0c525a932da98801676c9 else 0) else (if j = 432 then 0x3e9f29de2e005cbc468e8bf0e9a002632bc else 0)))) else (if j < 437 then (if j < 435 then (if j < 434 then (if j = 433 then 0x47dcca7635005d0c1663956bb96c256f6a4 else 0) else (if j = 434 then 0x429d1a661b005bbc7680946e598006686b3 else 0)) else (if j < 436 then (if j = 435 then 0x425c8a9de9051bccc27d952e1944016deb2 else 0) else (if j = 436 then 0x415c9a4a1e0d598ca66398ebb970016aecc else 0))) else (if j < 439 then (if j < 438 then (if j = 437 then 0x3f9caa320812190cae75946cc95c016cacb else 0) else (if j = 438 then 0x41da9a99bc1c175d167e9aebf90401712c3 else 0)) else (if j < 440 then (if j = 439 then 0x45d97b01dd1018fd0a5ba129990c01786b2 else 0) else (if j = 440 then 0x48962955ea37979c2268a965d878018e69d else 0))))))

private def uHint (j : Nat) : Nat := (if j < 418 then (if j < 137 then (if j < 133 then (if j < 119 then (if j = 116 then 0x8000192979861468ceabc55b69f50678dc9 else 0) else (if j = 119 then 0x800018159d825619be83c1daa9d11a7edc1 else 0)) else (if j < 134 then (if j = 133 then 0x800018cd3e59a6c5df4790af78860042989 else 0) else (if j < 135 then (if j = 134 then 0x800019398068e435aae091edf86dfb49990 else 0) else (if j = 135 then 0x800018e9896463461ef08eee786dfc4ad8d else 0)))) else (if j < 314 then (if j < 192 then (if j = 137 then 0x800018092e71e8263ef98d2de8920d43d9f else 0) else (if j < 313 then (if j = 192 then 0x800018b19a606685a6e9922e4865fe49588 else 0) else (if j = 313 then 0x80001656848e4f2ef904a25d8a11325f26c else 0))) else (if j < 326 then (if j = 314 then 0x8000175687838c5cb5a5a59e1a19116226c else 0) else (if j < 366 then (if j = 326 then 0x800018063e7f50e826ada95fe9e0fd6b242 else 0) else (if j = 366 then 0x80001949a16de058ca1c83da69dd8b8822d else 0))))) else (if j < 600 then (if j < 522 then (if j < 421 then (if j = 418 then 0x8000863e897c401d2eada7600914f96f271 else 0) else (if j = 421 then 0x800018b23082c598ef07ac1fd8d8f57625a else 0)) else (if j < 525 then (if j = 522 then 0x8000185ad38954c64615b01daa111a59262 else 0) else (if j < 526 then (if j = 525 then 0x800018a6d78ad115c252b1dd3a490754a7a else 0) else (if j = 526 then 0x80001986ab8d1464aa4cb39dda6cf555270 else 0)))) else (if j < 719 then (if j < 671 then (if j = 600 then 0x8000194a7e9813a4b662aeddcab0f352e7e else 0) else (if j < 714 then (if j = 671 then 0x800019ae4b4ea8c98d22b126a635e58c52f else 0) else (if j = 714 then 0x80001fdc13a31c16f1fe97501d1d1e8ae08 else 0))) else (if j < 723 then (if j = 719 then 0x800019f4d9e093d7da0195108d412a88602 else 0) else (if j < 765 then (if j = 723 then 0x80002ce401d759f7460798907d411a88600 else 0) else (if j = 765 then 0x8006cd72c10065d82d797e2a55c23d8dd82 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 109 oHint uHint (109+k)) 672 2 := by
  decide +kernel


theorem checked : Rows 109 110 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row109

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
