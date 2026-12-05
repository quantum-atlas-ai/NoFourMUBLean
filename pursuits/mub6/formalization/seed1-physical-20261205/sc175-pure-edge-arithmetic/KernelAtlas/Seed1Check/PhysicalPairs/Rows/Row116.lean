import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row116

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x496b1861b4dd29d5d8b845db5a1fff389be else 0) else (if j < 405 then (if j = 404 then 0x496c8845c5e42a45989d3f9cc9e3ff36dd4 else 0) else (if j = 405 then 0x442b4899a8e227b630b241db4a6fff321d3 else 0))) else (if j < 407 then (if j = 406 then 0x43ac78adaae869b5a097391cea6bff30de0 else 0) else (if j < 408 then (if j = 407 then 0x45eb18c598e0eaa5b0ad3f1c1a97ff33dc0 else 0) else (if j = 408 then 0x4369c91182de683600cc43da6adfff341b5 else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x47eaf85da6e7e755dcc7431d7a0bff311c8 else 0) else (if j < 411 then (if j = 410 then 0x47aca831bbeee805a0a63b1f39cfff2e5e4 else 0) else (if j = 411 then 0x422a68d185ebe655f8c83e1d3a8fff2c5ce else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x426958d185e7246668dc461b8a97ff2e1c3 else 0) else (if j = 413 then 0x3d2919655be9253660d23f1adb4bff2b9c3 else 0)) else (if j < 415 then (if j = 414 then 0x4469c89987e4a73650ca439c7a83ff2e9c1 else 0) else (if j = 415 then 0x45abc84da3e8ea85c89e3a1eda3bff2d9d6 else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x2e9f8b24803135d48b79a2d1e3afb9007a8 else 0) else (if j < 660 then (if j = 659 then 0x53cfa777ac680d05d28c39eb3781e523bff else 0) else (if j = 660 then 0x5b8ef837a5590ec5e2823a6e2741ce20bff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x5f0f07f37f670d855ab53d2c46e5c72d7ff else 0) else (if j = 662 then 0x4d0f8783cd6b8b4522a22fea17edfc24fff else 0)) else (if j < 664 then (if j = 663 then 0x530fa763aa6f0ad542c037a9d781e22c3ff else 0) else (if j = 664 then 0x544f67e7b462cd45529b34ec179de1243ff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x510dc7c3d363cbe5c2772e2ca7aa091d7ff else 0) else (if j < 667 then (if j = 666 then 0x500e17cfce63ca2592a22d6cb7d1fc1e7ff else 0) else (if j = 667 then 0x554dc83fcb594ca572952d2e87adee1cfff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x5acd77e3ab5fcd460e8035ae472de91f7ff else 0) else (if j = 669 then 0x5bce77b7896ecb84d2de376ad709d632fff else 0)) else (if j < 671 then (if j = 670 then 0x51cd876b897a0cb3471424ebd7c6012a7ff else 0) else (if j = 671 then 0x660d67575662d1d4daf137ef4631d32f3ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 274 then (if j < 163 then (if j < 146 then (if j < 140 then (if j < 139 then (if j = 136 then 0x800016965877537a066f9b6a6aa92b4420b else 0) else (if j = 139 then 0x8000144a784de5ba2a5460abc4ee587da3b else 0)) else (if j < 144 then (if j = 140 then 0x8000151e9a5aa50989fc622b65664179a43 else 0) else (if j < 145 then (if j = 144 then 0x800015da625221d94270642ae55e467da30 else 0) else (if j = 145 then 0x8000167a3e4c23d81ab264aac5624b7de27 else 0)))) else (if j < 157 then (if j < 147 then (if j = 146 then 0x8000156a6b65a398be3b666a657e377a642 else 0) else (if j < 148 then (if j = 147 then 0x8000155a2a5d25c91a6866aa65564a7ae35 else 0) else (if j = 148 then 0x800014d271596828765562eb45224d7a644 else 0))) else (if j < 158 then (if j = 157 then 0x800019ee3880162582889a2cc869bf36a1d else 0) else (if j < 162 then (if j = 158 then 0x800018da288dd9d6ca1995aab819e242e0d else 0) else (if j = 162 then 0x8000196a4d8f96454a62986d2879b93761c else 0))))) else (if j < 233 then (if j < 191 then (if j < 189 then (if j = 163 then 0x800019560d9019254e7697ebf85dd13e602 else 0) else (if j = 189 then 0x80001822657993291e339e6a9a394c42dfd else 0)) else (if j < 229 then (if j = 191 then 0x800016822989d799ca239ba96ab1314a9fa else 0) else (if j < 230 then (if j = 229 then 0x80001c6a86561ce871228ddf759a589b5a5 else 0) else (if j = 230 then 0x80001c2247609bd8cd448a5ec5de5a9c5a8 else 0)))) else (if j < 237 then (if j < 234 then (if j = 233 then 0x80001c4a127919a8255a8e1ec61e6498591 else 0) else (if j < 235 then (if j = 234 then 0x80001ae2795c5d588d69885f55d64c9a9bc else 0) else (if j = 235 then 0x80001c1a267d5d67b121901f95da7394d89 else 0))) else (if j < 272 then (if j = 237 then 0x80001b1e8767df17d5308da035b65b951a7 else 0) else (if j < 273 then (if j = 272 then 0x8000385959a4001d2abbaf592ae8c46d685 else 0) else (if j = 273 then 0x80078791b39ac01df285a25a7a31166fe76 else 0)))))) else (if j < 308 then (if j < 279 then (if j < 276 then (if j < 275 then (if j = 274 then 0x800019a16a978e896692ae99ba54f075258 else 0) else (if j = 275 then 0x800018918597498b7a87aa99ca60f17266e else 0)) else (if j < 277 then (if j = 276 then 0x8001c8156ea2401db29aab997aacd66fe82 else 0) else (if j < 278 then (if j = 277 then 0x800019897b96085b2a80af58da4ce475a6e else 0) else (if j = 278 then 0x800019396c9113694e7caa5a9a090177254 else 0)))) else (if j < 283 then (if j < 280 then (if j = 279 then 0x80001991799917983e3caa1b0a110f79637 else 0) else (if j < 282 then (if j = 280 then 0x80001925809a4f2a7a42ab1a2a50f975e55 else 0) else (if j = 282 then 0x800019fd689558b74a6bac1af9ed107a633 else 0))) else (if j < 284 then (if j = 283 then 0x800019d1988e56b8523fab1a79c91e7a639 else 0) else (if j < 291 then (if j = 284 then 0x800019b58799dec741efa75c09b52b7e619 else 0) else (if j = 291 then 0x80001a49629458682e2ead9a49cd067e23c else 0))))) else (if j < 388 then (if j < 384 then (if j < 312 then (if j = 308 then 0x800177299d9d401e8e85a6599a74ee6fa8c else 0) else (if j = 312 then 0x800019718d98d8b90deaa79af9e1187d635 else 0)) else (if j < 385 then (if j = 384 then 0x8000161120896cd86a5061135b2a227b26f else 0) else (if j < 386 then (if j = 385 then 0x800016c1678c26b8024e6415bae22777a58 else 0) else (if j = 386 then 0x80001565688b27793a5062d3dafe3079e62 else 0)))) else (if j < 469 then (if j < 466 then (if j = 388 then 0x80001579018f29aa32425e12eb4a237ba77 else 0) else (if j < 467 then (if j = 466 then 0x800015bd729466d7927d62544afa397825d else 0) else (if j = 467 then 0x800015a91292e6f922855e137b3a2c78e74 else 0))) else (if j < 470 then (if j = 469 then 0x8000161d729b6158926261956aee3677656 else 0) else (if j < 510 then (if j = 470 then 0x8000154586902218e69262549ae63e7725c else 0) else (if j = 510 then 0x803ffc84c8a0123b09b7bb6355ea8e3ade8 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 116 oHint uHint (116+k)) 656 11 := by
  decide +kernel


theorem checked : Rows 116 117 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row116

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
