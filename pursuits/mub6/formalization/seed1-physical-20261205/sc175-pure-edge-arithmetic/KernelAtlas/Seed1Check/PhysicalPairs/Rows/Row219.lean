import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row219

private def oHint (j : Nat) : Nat := (if j < 480 then (if j < 402 then (if j < 400 then (if j < 399 then (if j = 398 then 0x4b1655e8cbacb3e881b44c603ffe7b2ed8f else 0) else (if j = 399 then 0x49d6c654e59eb508d19148a0bffe8a2e189 else 0)) else (if j < 401 then (if j = 400 then 0x4b156690e899f679196a45611ffea328d8b else 0) else (if j = 401 then 0x4d9536c0fb8d77d9116a43a19ffe8f2a597 else 0))) else (if j < 478 then (if j < 477 then (if j = 402 then 0x4c152590d2adf418c9a84c208ffe8e2918f else 0) else (if j = 477 then 0x4f94c64ccc9ef5f85db748216ffe672d9a5 else 0)) else (if j < 479 then (if j = 478 then 0x4c949648c2a4f4f8a9a849216ffe882a18e else 0) else (if j = 479 then 0x5194458cd4a835a889b54b20fffe6c29dab else 0)))) else (if j < 484 then (if j < 482 then (if j < 481 then (if j = 480 then 0x5113d63cd29f3708f98145215ffe8c265a9 else 0) else (if j = 481 then 0x4e9415c0a7b174185dd34fe10ffe6b2c58e else 0)) else (if j < 483 then (if j = 482 then 0x5392464c98a4f668a5bd49224ffe74269a2 else 0) else (if j = 483 then 0x50934654d59976c8e19846e26ffe8825998 else 0))) else (if j < 486 then (if j < 485 then (if j = 484 then 0x55d2760cc49e373879ba48227ffe63265b5 else 0) else (if j = 485 then 0x5312355cabb1f558b5bd4c618ffe8122da3 else 0)) else (if j < 710 then (if j = 486 then 0x5412c584afacb56835e24fe1affe4f2a5a7 else 0) else (if j = 710 then 0x2cdd52d76fee441a615817ffffcca88e4c7 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 492 then (if j < 311 then (if j < 279 then (if j < 269 then (if j < 267 then (if j < 266 then (if j = 264 then 0x80001b87014e602539927d75a5f1fd7bd48 else 0) else (if j = 266 then 0x800019d1f25025d7d60878e478fa0d789a7 else 0)) else (if j < 268 then (if j = 267 then 0x80001985b359a7577e3171e3795e1775dbb else 0) else (if j = 268 then 0x800018bdb1702517d21a6a6369422b785c4 else 0))) else (if j < 274 then (if j < 271 then (if j = 269 then 0x80001969c655a5285a217123f91a0e7b1bd else 0) else (if j = 271 then 0x80001805726828685a4e65a1298e327a1d8 else 0)) else (if j < 277 then (if j = 274 then 0x800016e2548802ba6f06a262d9dce55fe69 else 0) else (if j < 278 then (if j = 277 then 0x8003876a5887801b06e99f2239a50d60a64 else 0) else (if j = 278 then 0x8000165e3e7fc9a9eb139f23798cee62e6d else 0))))) else (if j < 287 then (if j < 283 then (if j < 280 then (if j = 279 then 0x800017062a8b4e8922b29da269e90e5ea5d else 0) else (if j = 280 then 0x800016be3293c53ab2cb9ee1fa19075a26d else 0)) else (if j < 286 then (if j = 283 then 0x800017d25f784b78ded79ea2f9bcf861267 else 0) else (if j = 286 then 0x800016fda78de368920860a2093a4b7b9d6 else 0))) else (if j < 289 then (if j < 288 then (if j = 287 then 0x80001795697c6528be3e5f61c9623c7c5e0 else 0) else (if j = 288 then 0x80001781ca7364d8aa116962490a377ddc6 else 0)) else (if j < 290 then (if j = 289 then 0x8000177dba8520a9120564a318f6327edd1 else 0) else (if j < 309 then (if j = 290 then 0x80001969946a657899ec68a3c9621f7a5c1 else 0) else (if j = 309 then 0x8000167e588243aa871f9ce339b4ee5ea80 else 0)))))) else (if j < 471 then (if j < 366 then (if j < 356 then (if j < 354 then (if j = 311 then 0x8000190a487d8ce9e238a4a1d9250f5fe76 else 0) else (if j = 354 then 0x80392c320a645b9c7c81ffd378e11182975 else 0)) else (if j < 363 then (if j = 356 then 0x8038fda9c9621c871db9ffd41919177ed68 else 0) else (if j = 363 then 0x8000179ab797d4c5f6379e227b8cc7436a8 else 0))) else (if j < 376 then (if j < 368 then (if j = 366 then 0x8000193e919010b642429e21aba8d5406ac else 0) else (if j = 368 then 0x800018aa7a935265ba799e22abacc73e2b4 else 0)) else (if j < 378 then (if j = 376 then 0x800018ee6d959774e2529e239b54c8446a1 else 0) else (if j < 387 then (if j = 378 then 0x800018925a9615f4ee919da40ab8dc45ea8 else 0) else (if j = 387 then 0x8035572dcde1d48981337a580ffd5357de5 else 0))))) else (if j < 476 then (if j < 474 then (if j < 472 then (if j = 471 then 0x803576f1e8e3d349194d7b17affd4c59de7 else 0) else (if j = 472 then 0x8035f74580df136ab54c7898cffd64555da else 0)) else (if j < 475 then (if j = 474 then 0x803666e5c6e2546a112a7b17dffd54575e6 else 0) else (if j = 475 then 0x8035b665b6df1649d9567d57affd5058dde else 0))) else (if j < 488 then (if j < 487 then (if j = 476 then 0x803646fd9dde5439b1777d586ffd4f595d1 else 0) else (if j = 487 then 0x8000184d589e249736055dd789c24a80656 else 0)) else (if j < 489 then (if j = 488 then 0x80001845a68ce4370a0d63d7a9864981648 else 0) else (if j < 490 then (if j = 489 then 0x8000193d3e8e25d791f85cd7c98e4a81a5f else 0) else (if j = 490 then 0x800017096793e5c8a2025d99b9964e83a30 else 0))))))) else (if j < 573 then (if j < 564 then (if j < 497 then (if j < 495 then (if j < 493 then (if j = 492 then 0x80001975717de69662366356b966497ee6d else 0) else (if j = 493 then 0x800017b98e7e24e81a34619949664382a41 else 0)) else (if j < 496 then (if j = 495 then 0x80001731669068274237609849ae547e644 else 0) else (if j = 496 then 0x800017098192a3977a57615879a63f8024c else 0))) else (if j < 501 then (if j < 499 then (if j = 497 then 0x80001791b079a76706496618596a4d7f641 else 0) else (if j = 499 then 0x8000173d218d26a89e485b19a996458164c else 0)) else (if j < 562 then (if j = 501 then 0x800016496c8028e8b2445f9a697a5281a29 else 0) else (if j < 563 then (if j = 562 then 0x8000193e0e4b2107369d5cdfd7ae0981299 else 0) else (if j = 563 then 0x80001725bf5e24b8a28f601f1855dd84a8f else 0))))) else (if j < 568 then (if j < 566 then (if j < 565 then (if j = 564 then 0x800017660943655842ae5b201825f680e94 else 0) else (if j = 565 then 0x8000177e0a5c64b80a5c5fdfe809f383683 else 0)) else (if j < 567 then (if j = 566 then 0x8000155e1b5ca4b99a6e5e603891c386e85 else 0) else (if j = 567 then 0x800019324c569da77a575d6077ae0283a89 else 0))) else (if j < 570 then (if j < 569 then (if j = 568 then 0x8000169e3d65a2e89e3260e09825db8627a else 0) else (if j = 569 then 0x8000176a1760e0488e665fdff821d98628a else 0)) else (if j < 571 then (if j = 570 then 0x80001769d75e27b73691631f57edfb8028d else 0) else (if j < 572 then (if j = 571 then 0x800016b1e27124b84e5364df9821d785e81 else 0) else (if j = 572 then 0x800017f9e359e3577aa7611f87e1ef8169b else 0)))))) else (if j < 687 then (if j < 628 then (if j < 623 then (if j < 574 then (if j = 573 then 0x800018ba0668e316be4b641fc7920482285 else 0) else (if j = 574 then 0x8000181a445562e7266c5f20b74e0f84688 else 0)) else (if j < 625 then (if j = 623 then 0x8000184d805432b61e6f909acc6d5c4d264 else 0) else (if j = 625 then 0x80001805765cb0069675911b4c315750e60 else 0))) else (if j < 680 then (if j < 676 then (if j = 628 then 0x8000190d1f5834d6b24894dacc854350a57 else 0) else (if j = 676 then 0x800017e9aa87d5ba22528711ba35769ae5e else 0)) else (if j < 684 then (if j = 680 then 0x80001dc0a5849787f2677f4fab755f96e73 else 0) else (if j < 685 then (if j = 684 then 0x80024ffc32781c1776577d112b915c94e67 else 0) else (if j = 685 then 0x80001b5cd98ed729265880901b0d5e9b271 else 0))))) else (if j < 716 then (if j < 714 then (if j < 713 then (if j = 687 then 0x80001935249bd5f9a65280d09ab9689c271 else 0) else (if j = 713 then 0x80027ffc6b791ae6b65e7c112b99659266b else 0)) else (if j < 715 then (if j = 714 then 0x800b0ffc8c631f96ee3c7bd55add878da47 else 0) else (if j = 715 then 0x80001db47c8d1578467b7b8e7b915b9a685 else 0))) else (if j < 723 then (if j < 718 then (if j = 716 then 0x80001e604a87d8a84e647d8f1bad509aa75 else 0) else (if j = 718 then 0x80053ffc50711ac77e6879519b616c9466d else 0)) else (if j < 778 then (if j = 723 then 0x80062ffc8365dd975e3d79938b497190e5c else 0) else (if j < 780 then (if j = 778 then 0x8000185d634e2646675790ad67de314cd86 else 0) else (if j = 780 then 0x800017c55965a8a5e7238e6c97de3c4b199 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 219 oHint uHint (219+k)) 560 4 := by
  decide +kernel


theorem checked : Rows 219 220 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row219

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
