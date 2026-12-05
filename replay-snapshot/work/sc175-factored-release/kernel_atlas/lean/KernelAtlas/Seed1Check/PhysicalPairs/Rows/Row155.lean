import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row155

private def oHint (j : Nat) : Nat := (if j < 326 then (if j < 201 then (if j < 198 then (if j < 197 then (if j = 196 then 0x4adcdb0c826b9f2b5e62a55f3b363c9c801 else 0) else (if j = 197 then 0x4c5cda3c716ca2ab127da3e04afa3a9d801 else 0)) else (if j < 199 then (if j = 198 then 0x4cdb0adc946ce19a7e6ba0df3b524c9b001 else 0) else (if j < 200 then (if j = 199 then 0x4fdb0a4c6970e4ca567f9b9f9b465b9b801 else 0) else (if j = 200 then 0x4f1b8a0c4d6c247b1693a1605af2489cc01 else 0)))) else (if j < 205 then (if j < 204 then (if j = 201 then 0x4f1a2b048a66a29a6a7b9d5e7b6e609ac01 else 0) else (if j = 204 then 0x501b0aa04a68e3db068d9ddf5b36579c401 else 0)) else (if j < 206 then (if j = 205 then 0x4c9afb307f67df8b526ca3decb524a9ac01 else 0) else (if j < 325 then (if j = 206 then 0x4e5afa845c74a25b1663a25feb22499a801 else 0) else (if j = 325 then 0x8bf518177a2320f6ca403a7243c658ffc9b else 0))))) else (if j < 767 then (if j < 416 then (if j < 331 then (if j = 326 then 0x8873885f802820b5d6543ef133ae5effc99 else 0) else (if j = 331 then 0x8473180b672d1d57464a3f6fd3de4effcb3 else 0)) else (if j < 417 then (if j = 416 then 0x8af4d7878d269e470a5f3ef003766affcb0 else 0) else (if j < 766 then (if j = 417 then 0x8b7526ff843498d7d2794130d34e4dffcc3 else 0) else (if j = 766 then 0xb02b00fa7a6e688906d169647d3ea500624 else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0xb0ab00da756ee85952ca69e65d129f00615 else 0) else (if j < 779 then (if j = 778 then 0xadac809a7f79a8f8f6b16923ad96c100601 else 0) else (if j = 779 then 0xb02b30e2786fe788e2eb6aa6dd128800622 else 0))) else (if j < 781 then (if j = 780 then 0xacec603e758028f906b56a257d86b4005f2 else 0) else (if j < 782 then (if j = 781 then 0xadebf152817267d8eeb366252d7ea800613 else 0) else (if j = 782 then 0xaeeb71167475e7190ec567e7ad4e9300607 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 415 then (if j < 301 then (if j < 282 then (if j < 276 then (if j < 274 then (if j < 273 then (if j = 272 then 0x8001b4f94aa98a18a3ff868ed9725c37f70 else 0) else (if j = 273 then 0x8004553d7ca7c47923ff8750793e573f749 else 0)) else (if j < 275 then (if j = 274 then 0x8000169d6c981705f796884f89765938358 else 0) else (if j = 275 then 0x800015cd5f9e93468fd4880ea97a623436e else 0))) else (if j < 278 then (if j < 277 then (if j = 276 then 0x800015a943a78e97e3cb898f899a5c35358 else 0) else (if j = 277 then 0x8000174d7593d63667638b513966503bb2f else 0)) else (if j < 279 then (if j = 278 then 0x800016354e951b65c7a2874ee96a6533b6d else 0) else (if j < 280 then (if j = 279 then 0x800016c16c99a015372a881089965c39336 else 0) else (if j = 280 then 0x800016c5709bdc35eb2e89d0f99e5739b2c else 0))))) else (if j < 296 then (if j < 293 then (if j < 284 then (if j = 282 then 0x800016fd6b931f84f74f879029765d39744 else 0) else (if j = 284 then 0x800017297897a584fac88811f98e5e3cf0f else 0)) else (if j < 294 then (if j = 293 then 0x80001a4e3b94e14479af9fa528763d58972 else 0) else (if j < 295 then (if j = 294 then 0x80001ae66c9a2802555ea3e67842345416f else 0) else (if j = 295 then 0x80001a92549aedb2d908a52567fa375358c else 0)))) else (if j < 298 then (if j < 297 then (if j = 296 then 0x80001a927ba331c170d8a4e6a7d63452d85 else 0) else (if j = 297 then 0x80001a668aa62e829cb1a326684a335097f else 0)) else (if j < 299 then (if j = 298 then 0x800019f6609fa5b4393a9ea5788a3c5517b else 0) else (if j < 300 then (if j = 299 then 0x80001a2e6c981d84e9999e6638b23f56163 else 0) else (if j = 300 then 0x8000194e429d92b7360198e538fe4b5b55a else 0)))))) else (if j < 334 then (if j < 305 then (if j < 303 then (if j < 302 then (if j = 301 then 0x80001a125a9626d3817d9e2608323b58d7a else 0) else (if j = 302 then 0x80001a22529059f555f39c65e8a2425b15e else 0)) else (if j < 304 then (if j = 303 then 0x80001a8a598ae573c591a166282a3a57575 else 0) else (if j = 304 then 0x80001a72949829c350fca2e7683e3551970 else 0))) else (if j < 308 then (if j < 306 then (if j = 305 then 0x800019425496dcb5f1bb98e5a8a6455a16f else 0) else (if j = 306 then 0x8000186e3da7031a3e539425194e5a5f146 else 0)) else (if j < 332 then (if j = 308 then 0x8000152152a8ce47a7ef894ea9866732f6b else 0) else (if j < 333 then (if j = 332 then 0x80001a5a7493e544a129a22638623a52d75 else 0) else (if j = 333 then 0x800019764c999bf6998d9b2518c64657572 else 0))))) else (if j < 398 then (if j < 336 then (if j < 335 then (if j = 334 then 0x800019866290647589529ca5a8563f57980 else 0) else (if j = 335 then 0x800019ae6095534751da9ae5b8ea4a5855b else 0)) else (if j < 337 then (if j = 336 then 0x800018de53a08f488de2972549265057963 else 0) else (if j < 378 then (if j = 337 then 0x800019c68698a1a599259be7185e3c56573 else 0) else (if j = 378 then 0x800018d9449829354a3e8d127a36be5b5ef else 0)))) else (if j < 400 then (if j < 399 then (if j = 398 then 0x8000198ec365665615519f13f79e6047ee2 else 0) else (if j = 399 then 0x800019cb1f4ee9a5bd1fa1d3579e62426f6 else 0)) else (if j < 401 then (if j = 400 then 0x800018fb3f4d2e54f9229ed247d2753fafb else 0) else (if j < 402 then (if j = 401 then 0x800019f73a3a6b267907a293e78a5f402fa else 0) else (if j = 402 then 0x8000188ad6612995f1669c93a7ce6245aeb else 0))))))) else (if j < 496 then (if j < 483 then (if j < 464 then (if j < 462 then (if j < 458 then (if j = 415 then 0x803ffc5d6b85e0a5361bce9eb7521066560 else 0) else (if j = 458 then 0x80001a29924aa627aa6f9fd3968e3389653 else 0)) else (if j < 463 then (if j = 462 then 0x8000191dcc4a62d6e6de9d938682168f263 else 0) else (if j = 463 then 0x8000187dce5f5e471eec9b552669fc93a5c else 0))) else (if j < 477 then (if j < 465 then (if j = 464 then 0x800018e5ae51a3d7b2ab9c13f6aa1d8b65f else 0) else (if j = 465 then 0x800018a9a955210756f59d53966e088ee75 else 0)) else (if j < 478 then (if j = 477 then 0x80001a62aa55e466d563a0d4c77a5c47ade else 0) else (if j < 480 then (if j = 478 then 0x8000196ad35569b5797e9d5327da6c43eeb else 0) else (if j = 480 then 0x80001946d45769c6ad319ed407926545ae8 else 0))))) else (if j < 491 then (if j < 488 then (if j < 487 then (if j = 483 then 0x8000194ee04369e6757d9dd427ca6042eec else 0) else (if j = 487 then 0x803ff7a9f6f2dea7b88ba095d4925e55f50 else 0)) else (if j < 489 then (if j = 488 then 0x803ff8124ad821d6f884a053a506724b36d else 0) else (if j < 490 then (if j = 489 then 0x803ff8b5e3d8def898859f55a4de4c51369 else 0) else (if j = 490 then 0x803ff799d0e36368a86aa653d4da614df63 else 0)))) else (if j < 493 then (if j < 492 then (if j = 491 then 0x803ff75629cd6527d88f9a14d4ee4c58369 else 0) else (if j = 492 then 0x803ff84240bba1d6fcef9b1485325f50b63 else 0)) else (if j < 494 then (if j = 493 then 0x803ff83dfbc323081cbea612e5426b46f6a else 0) else (if j < 495 then (if j = 494 then 0x803ff70ddbd2e297b10b9c95e4c64f5d340 else 0) else (if j = 495 then 0x803ff62e0cdc25873cdda01444d26758747 else 0)))))) else (if j < 548 then (if j < 500 then (if j < 498 then (if j < 497 then (if j = 496 then 0x803ff719e0e3213724fda69434d27750b3c else 0) else (if j = 497 then 0x803ff71655bb26f6a8e99f924552774d363 else 0)) else (if j < 499 then (if j = 498 then 0x803ff79d9ac4a57968c5a194b5064155b5c else 0) else (if j = 499 then 0x803ff75573d8a2690cf8a6d504de565473e else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0x803ff5e9f5c2a907b1129b5484f64c60745 else 0) else (if j = 501 then 0x803ff671d5c5e87870dda61295266650355 else 0)) else (if j < 508 then (if j = 502 then 0x803ff705d9bc65577d49a313b5366953b3a else 0) else (if j < 509 then (if j = 508 then 0x80001931af556017f2b59d14468a1090657 else 0) else (if j = 509 then 0x800019617e48e39842bf9f52b68a1e8b66f else 0))))) else (if j < 637 then (if j < 553 then (if j < 551 then (if j = 548 then 0x800018615ba86726e1be65211ab65b8d91e else 0) else (if j = 551 then 0x80001779f6a322f86d545ca23ad25290d23 else 0)) else (if j < 615 then (if j = 553 then 0x8000195d46a5a2278dc564617aaa4791521 else 0) else (if j < 636 then (if j = 615 then 0x80001a3e5b7b20c671859ce00979a86d1d9 else 0) else (if j = 636 then 0x800018828586de65061c7ee579556770a32 else 0)))) else (if j < 645 then (if j < 644 then (if j = 637 then 0x800018ba6c9719a54e217924f9917075623 else 0) else (if j = 644 then 0x800018d24c9e55a5525f76e42999777562f else 0)) else (if j < 707 then (if j = 645 then 0x80001942927edd850a0d81a5d925676d639 else 0) else (if j < 708 then (if j = 707 then 0x800017de72991ab4da54776559916a76228 else 0) else (if j = 708 then 0x8000182649ab1245927f6de489cd807be1b else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 155 oHint uHint (155+k)) 624 4 := by
  decide +kernel


theorem checked : Rows 155 156 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row155

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
