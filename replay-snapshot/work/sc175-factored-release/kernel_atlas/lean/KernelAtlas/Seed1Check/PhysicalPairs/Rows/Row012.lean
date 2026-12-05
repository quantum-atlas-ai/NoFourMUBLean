import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row012

private def oHint (j : Nat) : Nat := (if j < 399 then (if j < 222 then (if j < 218 then (if j < 216 then (if j < 215 then (if j = 40 then 0x52aed222babc49fffd1f36f2d16b8d951a0 else 0) else (if j = 215 then 0x462d0363ff88dc42ae8e56a75365a0817ae else 0)) else (if j < 217 then (if j = 216 then 0x462ce28fff7fdf02faa95a2583918582fc5 else 0) else (if j = 217 then 0x42ad524bff795f032acb54e7934d89817cc else 0))) else (if j < 220 then (if j < 219 then (if j = 218 then 0x466bb34fff7a9f12a6a2532623b59d81fbb else 0) else (if j = 219 then 0x49ab342bff8a5c522e7459e523c5a385b99 else 0)) else (if j < 221 then (if j = 220 then 0x45ac23ffff8fdc119e915268138da883f97 else 0) else (if j = 221 then 0x426c5267ff839ec25ed15a27538573857b4 else 0)))) else (if j < 226 then (if j < 224 then (if j < 223 then (if j = 222 then 0x3d6d11ffff7b9f228efa536993317383fc4 else 0) else (if j = 223 then 0x3dad928bff7ade52e6cf4f2a83398b7afd0 else 0)) else (if j < 225 then (if j = 224 then 0x426c5343ff7e1d12faa15567b379907dfc4 else 0) else (if j = 225 then 0x3d6c81c3ff70a1430af25468237168803e2 else 0))) else (if j < 228 then (if j < 227 then (if j = 226 then 0x406d0333ff885c923eb25329f3698c7e7b0 else 0) else (if j = 227 then 0x452b746bff8d5a22267b5767e3ad9f81792 else 0)) else (if j < 398 then (if j = 228 then 0x42ab531bff7f5f21eec851e813a58d837af else 0) else (if j = 398 then 0x687cde7143381b1ffc99f6cb65c011e764f else 0))))) else (if j < 481 then (if j < 477 then (if j < 401 then (if j < 400 then (if j = 399 then 0x6a3bded5911e1f8f4c80f08a86e001e3a4c else 0) else (if j = 400 then 0x62382e11b612e26ef0a6df10370c01d5666 else 0)) else (if j < 402 then (if j = 401 then 0x633a5f3db30ae3cef466e84bb72001e5e41 else 0) else (if j = 402 then 0x623c3e894632dd5f7ca1ec8b564801ebe54 else 0))) else (if j < 479 then (if j < 478 then (if j = 477 then 0x66fc8ef94c279d4ffc90fc8c056829ea21f else 0) else (if j = 478 then 0x62bc0eb95f1c5ecfc8aef50d95f401e4e3f else 0)) else (if j < 480 then (if j = 479 then 0x5f7dff3d1a3adc9ffc6ef809356013fc62f else 0) else (if j = 480 then 0x5dbb2ed55025615fec66ec0d55dc01ec24f else 0)))) else (if j < 485 then (if j < 483 then (if j < 482 then (if j = 481 then 0x60bc1e351d381a9ffcd7f88ee4d433e7a27 else 0) else (if j = 482 then 0x5a7aae951e275e8ffcc7f3d0d4cc2ce8220 else 0)) else (if j < 484 then (if j = 483 then 0x5c7b6f5d6e10e1cf249eee0c566c01eea2a else 0) else (if j = 484 then 0x597d2fb12222de9ffc8cfacba52016fae0d else 0))) else (if j < 762 then (if j < 486 then (if j = 485 then 0x573c5e9500369dcffcb1f10de5000ff4e37 else 0) else (if j = 486 then 0x5afccec5033a99dffccefd0de45841f4203 else 0)) else (if j < 775 then (if j = 762 then 0xb89a561e00e52982c59c56154ffdec3ee7b else 0) else (if j = 775 then 0x9e3a89a64068fff0d56da87fe7367d124db else 0))))))

private def uHint (j : Nat) : Nat := (if j < 369 then (if j < 338 then (if j < 285 then (if j < 143 then (if j < 80 then (if j < 79 then (if j = 51 then 0x803746a1a4f28deacd47900ebffd336cdeb else 0) else (if j = 79 then 0x800017d1b37b24287e11679d77962098622 else 0)) else (if j < 81 then (if j = 80 then 0x800016559b79a638be5a65db379e2f99e37 else 0) else (if j = 81 then 0x800017c9fa65e1384e596f9dd7260d99a26 else 0))) else (if j < 270 then (if j < 204 then (if j = 143 then 0x800018f14d6ce9544f2886e8d78e195ede0 else 0) else (if j = 204 then 0x800018f13264e7c5e318882857aa185f9d8 else 0)) else (if j < 282 then (if j = 270 then 0x803ffb71b73c6acb210a52dd8b711dac62f else 0) else (if j = 282 then 0x803ff519b884aecd18bb57516b3ccfd4ea3 else 0)))) else (if j < 304 then (if j < 301 then (if j < 294 then (if j = 285 then 0x803ff571aa95f16d1c465a0f5b44c7dce9e else 0) else (if j = 294 then 0x803ff54a2e70c29d0f51486e669670b1123 else 0)) else (if j < 303 then (if j = 301 then 0x803ff381f978866d3f914fade6e668ac516 else 0) else (if j = 303 then 0x803ff54a145e04cd3f884c6c472a69af91c else 0))) else (if j < 334 then (if j < 332 then (if j = 304 then 0x803ff582496d463bdb484facb6ce79a9926 else 0) else (if j = 332 then 0x803ff5c20171815d8f5548ec770a81a9532 else 0)) else (if j < 337 then (if j = 334 then 0x803ff429c97a85ed679050ab776a75a5928 else 0) else (if j = 337 then 0x803ff4d60e87402d0b5f4f2dd6b6a1a091c else 0))))) else (if j < 346 then (if j < 342 then (if j < 340 then (if j < 339 then (if j = 338 then 0x800018d1a67ee51791f6815418f9b095e75 else 0) else (if j = 339 then 0x80001969b07663d71e1980954901a79227d else 0)) else (if j < 341 then (if j = 340 then 0x80001949e17222676e017b154931a992e80 else 0) else (if j = 341 then 0x80001809ac71e717aa3079957881c895a86 else 0))) else (if j < 344 then (if j < 343 then (if j = 342 then 0x80001875d36064d80e3c7296d8a5c594e89 else 0) else (if j = 343 then 0x800017f9f9682327ea3b7216d8a5bd94696 else 0)) else (if j < 345 then (if j = 344 then 0x800019ad8a7522481a0c80d53901a795e6d else 0) else (if j = 345 then 0x80001875e473226839fb781548fdb49727e else 0)))) else (if j < 364 then (if j < 362 then (if j < 361 then (if j = 346 then 0x80001915cc62a0a82e4e74d7d8a9b093689 else 0) else (if j = 361 then 0x8000198236591fb6f64e56dfd6224e8de98 else 0)) else (if j < 363 then (if j = 362 then 0x8000186a2e6623f6ea275a20361e508ce89 else 0) else (if j = 363 then 0x800016ce695da507be2d56e05656418ee8f else 0))) else (if j < 366 then (if j < 365 then (if j = 364 then 0x8000197e19656395e2435ba015ca5f8ae92 else 0) else (if j = 365 then 0x800018aa4e56a4662e5d55e055e25a8c2a0 else 0)) else (if j < 367 then (if j = 366 then 0x800018164b55e1a7fa3d555fb67e3f90291 else 0) else (if j < 368 then (if j = 367 then 0x8000199e31532426464a559fe5ea688ca95 else 0) else (if j = 368 then 0x8000179e4353a327c66255df66663b8fa9f else 0))))))) else (if j < 575 then (if j < 512 then (if j < 377 then (if j < 371 then (if j < 370 then (if j = 369 then 0x8000192e204de336be7b565f060e558daa7 else 0) else (if j = 370 then 0x80001951f0606555f66b5d1f05ce608aa9c else 0)) else (if j < 376 then (if j = 371 then 0x8000181e0569a6768a465d5fb5fe528be8f else 0) else (if j = 376 then 0x8000183a43586726863b56a0b5ee678b28c else 0))) else (if j < 507 then (if j < 378 then (if j = 377 then 0x8000195a2f5767254a5c582085967789296 else 0) else (if j = 378 then 0x800017a23d52a5f71e6c57e175ee6088a8c else 0)) else (if j < 511 then (if j = 507 then 0x803ff6de0295176597158413455e2386f28 else 0) else (if j = 511 then 0x803c1cb2056331f89401fa5795196b8fdac else 0)))) else (if j < 518 then (if j < 516 then (if j < 515 then (if j = 512 then 0x803279963e6f2abbd801cb18b62da390dd8 else 0) else (if j = 515 then 0x803dbee5915bae93e169ffdc34b5628698e else 0)) else (if j < 517 then (if j = 516 then 0x803e2d45dd4ef577a45affd954f55d8d997 else 0) else (if j = 517 then 0x803e8e419562b4f61081ffdac4b95b8a99d else 0))) else (if j < 532 then (if j < 519 then (if j = 518 then 0x803a2c51f46e3437f801eb19752d748fdbb else 0) else (if j = 519 then 0x803d8fb5635ea7025e30ffded4796881582 else 0)) else (if j < 551 then (if j = 532 then 0x8000186e4f8ed9d5765d9a9cf9612b6ea8c else 0) else (if j = 551 then 0x800019e6898a91651e73a41ac9ad1a69a9a else 0))))) else (if j < 591 then (if j < 582 then (if j < 578 then (if j < 577 then (if j = 575 then 0x80398f1dcb55a4429231ffceb74974885a9 else 0) else (if j = 577 then 0x80396f09ab4a21442a4effd017397286da1 else 0)) else (if j < 580 then (if j = 578 then 0x8039ef2dc4571d22ba94ffcf66f57e8ada1 else 0) else (if j = 580 then 0x8039df4da649d8f436c4ffd006f97d8ad97 else 0))) else (if j < 588 then (if j < 586 then (if j = 582 then 0x803a4ef59755586492acffd156bd7c8819d else 0) else (if j = 586 then 0x8035daf2166aeb7b3801df9855e58b8d9c3 else 0)) else (if j < 590 then (if j = 588 then 0x803088d64975648d8801c358c665b1905df else 0) else (if j = 590 then 0x803c8e0d92672f87308fffda14d1638a19c else 0)))) else (if j < 632 then (if j < 596 then (if j < 595 then (if j = 591 then 0x80352b020370eeba4001d759e5d5918d5ca else 0) else (if j = 595 then 0x803bcef1546268a5059effdc64ad6a8558b else 0)) else (if j < 617 then (if j = 596 then 0x803cce9d9d69ef945d09ffdb34896889d98 else 0) else (if j = 617 then 0x803536e583507ff59e1e58e0c553907a1c7 else 0))) else (if j < 746 then (if j < 653 then (if j = 632 then 0x803ff18e3facddc7130bb00fca3a2c95935 else 0) else (if j = 653 then 0x8039def1835c0d45fafcffd22665878b593 else 0)) else (if j < 749 then (if j = 746 then 0x80087d5001cc58574627894f7be94c9664a else 0) else (if j < 750 then (if j = 749 then 0x800b4eb001a85ab6ea4c87126ae17a94244 else 0) else (if j = 750 then 0x80083fac018d1c173e4f89912add7398a47 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 12 oHint uHint (12+k)) 768 3 := by
  decide +kernel


theorem checked : Rows 12 13 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row012

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
