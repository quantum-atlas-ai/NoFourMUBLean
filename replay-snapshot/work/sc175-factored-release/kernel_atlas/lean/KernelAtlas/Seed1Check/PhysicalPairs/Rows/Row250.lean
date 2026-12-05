import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row250

private def oHint (j : Nat) : Nat := (if j < 691 then (if j < 604 then (if j < 599 then (if j < 527 then (if j < 526 then (if j = 525 then 0x4b6faffd2791c6d43f1376e33724d57a374 else 0) else (if j = 526 then 0x4c2e5ffd1a92ccf34af47c22e73cd080b49 else 0)) else (if j < 528 then (if j = 527 then 0x4b2e3ffcbd924c9497077d241734c278763 else 0) else (if j < 530 then (if j = 528 then 0x4caedffd0d8e8c13e2fd84605770c778b6b else 0) else (if j = 530 then 0x46abaffcd38d4f641ef677e43714bf7ef66 else 0)))) else (if j < 601 then (if j < 600 then (if j = 599 then 0x4defaffd2194c82442f680a00814d476b54 else 0) else (if j = 600 then 0x48ac4ffcf593cc0402f56f257748d982f40 else 0)) else (if j < 602 then (if j = 601 then 0x4a6ddffcff92cdc3cae383a077e8bc7bb4f else 0) else (if j < 603 then (if j = 602 then 0x4b2dcffd409148c3f6f17a5f97f8e07c358 else 0) else (if j = 603 then 0x476cbffd098e8c0456e67de027fcc379f66 else 0))))) else (if j < 634 then (if j < 606 then (if j < 605 then (if j = 604 then 0x4aae2ffd4a958843f2dd7cdec890db7cb39 else 0) else (if j = 605 then 0x466b0ffcfc9010b366dc7922f788bd83f47 else 0)) else (if j < 607 then (if j = 606 then 0x47ab6ffcff948df3d6d674e317fccd82f2e else 0) else (if j < 633 then (if j = 607 then 0x432cdffd2a940d737acf7ddea888ad7f75b else 0) else (if j = 633 then 0x70c68ffc8260d80d213ce70ca55987df546 else 0)))) else (if j < 688 then (if j < 635 then (if j = 634 then 0x7403afb4a65d546e053bffc535c181dfd44 else 0) else (if j = 635 then 0x7d855ff45d5a58adc14bffca751d8dd5d33 else 0)) else (if j < 689 then (if j = 688 then 0x8348aed0aa65989d1544ffca94dda1c556d else 0) else (if j < 690 then (if j = 689 then 0x7ac66ffc966057cd3927f94a54bd9ad894e else 0) else (if j = 690 then 0x80089ffc9e5d1a4c553ce750b451b6d2546 else 0)))))) else (if j < 701 then (if j < 696 then (if j < 693 then (if j < 692 then (if j = 691 then 0x83860ffcae5957bd0539f60bd4c9bed4d2a else 0) else (if j = 692 then 0x8ac95ffcb7539b0c4140f08ff3f1d5ce933 else 0)) else (if j < 694 then (if j = 693 then 0x88c8fffc7659db4cc543fbcdd44db9c9d42 else 0) else (if j < 695 then (if j = 694 then 0x8d4a1f5487611b2ca14affce4421bbbe161 else 0) else (if j = 695 then 0x904a1faca3599bec6937ffcf635dc9c315c else 0)))) else (if j < 698 then (if j < 697 then (if j = 696 then 0x8d477ffc955799bce93fffcda419c6c9d33 else 0) else (if j = 697 then 0x8d077ffcad469add3545fe0ca499cfcf50b else 0)) else (if j < 699 then (if j = 698 then 0x910a7fa47f535bdcc961ffcd84bdcbbed32 else 0) else (if j < 700 then (if j = 699 then 0x944b6ffc814edd2c4965f491c44dddbe128 else 0) else (if j = 700 then 0x960c3fb086561d5c3557ffcf83e9d7b9550 else 0))))) else (if j < 706 then (if j < 703 then (if j < 702 then (if j = 701 then 0x974c3ff058581d9c5162ffd0b415d3b3d4b else 0) else (if j = 702 then 0x990b2f80be50dbac5951ffcfe3b9e4bb93f else 0)) else (if j < 704 then (if j = 703 then 0x97cbeffca4495dcc1d58f8528365e0bed3c else 0) else (if j < 705 then (if j = 704 then 0x994d8f04c1569d7bfd50ffd07391ddb256b else 0) else (if j = 705 then 0x9e8d3ffca7421e4c1d6afe5123d5f2b792b else 0)))) else (if j < 747 then (if j < 745 then (if j = 706 then 0xa04f2fe8924adf5bb169ffd163d9efabd50 else 0) else (if j < 746 then (if j = 745 then 0xa08e4fa4cb3f5eec0960ffd1f371edb2d46 else 0) else (if j = 746 then 0xa1cf9eb10e3f5f6c194fffd2c335e8ac965 else 0))) else (if j < 748 then (if j = 747 then 0xa5509ffce52aa0dbc974fbd26411fbaa939 else 0) else (if j < 749 then (if j = 748 then 0xa2d11ebd213920cbbd52ffd153b9eda6d6b else 0) else (if j = 749 then 0xa551adf5682d20ac3551ffd243b9e8a4d6a else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 383 then (if j < 285 then (if j < 274 then (if j < 269 then (if j < 267 then (if j = 266 then 0x80001eaa3748dfd4add5d5e732b5cf5326a else 0) else (if j < 268 then (if j = 267 then 0x80001ec20849e15441fdd7268295d652e74 else 0) else (if j = 268 then 0x80001eb61d53a03431dcd6e75265d154272 else 0))) else (if j < 270 then (if j = 269 then 0x80001ea61e40e02525eed4a79291d452672 else 0) else (if j < 271 then (if j = 270 then 0x80016ffde848e24461bce023e30dcb4c680 else 0) else (if j = 271 then 0x80001d41ef48a3153a21c766b305eb5766d else 0)))) else (if j < 282 then (if j < 278 then (if j = 274 then 0x80001989bb75e7f2c2d7522dc7c63b6ddff else 0) else (if j < 279 then (if j = 278 then 0x80001959a76d2dd2e2b850ae37ba486b200 else 0) else (if j = 279 then 0x80001979b07f73026e2a4c2d1826436f9fc else 0))) else (if j < 283 then (if j = 282 then 0x800019d19d76319152a94cee37c64f6b606 else 0) else (if j < 284 then (if j = 283 then 0x800019b9d76e6f52b65f506f17764e6ddf3 else 0) else (if j = 284 then 0x80001975a3853a1269b647acc8564f6fdf9 else 0))))) else (if j < 347 then (if j < 289 then (if j < 286 then (if j = 285 then 0x800019e99a88fad139d4476cd82e5e6e1fc else 0) else (if j < 287 then (if j = 286 then 0x80001d4a2960dfe4c5d5cae7c2c5d959e65 else 0) else (if j = 287 then 0x80001d61fb512145320aca6762c9e25766e else 0))) else (if j < 290 then (if j = 289 then 0x80001d6238589df575d4cc6852b9d457a67 else 0) else (if j < 291 then (if j = 290 then 0x80001f8209496124e1aadc273249cf51275 else 0) else (if j = 291 then 0x80001a118f78b3e2f611516c181e4b6d5fb else 0)))) else (if j < 379 then (if j < 357 then (if j = 347 then 0x8000185d7583defa85cf9097c3da818d692 else 0) else (if j < 359 then (if j = 357 then 0x8000156a5995e1b8e1a42b3927d1c1a058f else 0) else (if j = 359 then 0x8000157a2d88aa8865923475e80dcb9e590 else 0))) else (if j < 381 then (if j < 380 then (if j = 379 then 0x803b78e5215d5acffd895477a229b4dbd84 else 0) else (if j = 380 then 0x803c88cd62481ecffd6455f70255acdb984 else 0)) else (if j < 382 then (if j = 381 then 0x803e88ed4f535feffd2f4dbc0145a7e417d else 0) else (if j = 382 then 0x803c88815b5e1e7ffd2b54779225aada993 else 0)))))) else (if j < 409 then (if j < 394 then (if j < 391 then (if j < 389 then (if j = 383 then 0x803f484d9547238ffd0852b951d19ae2185 else 0) else (if j < 390 then (if j = 389 then 0x803b5871305cd8cffdb857b4f2b1b2de579 else 0) else (if j = 390 then 0x803c087558471f9ffd7a59335341a6db580 else 0))) else (if j < 392 then (if j = 391 then 0x803db7e16b571daffd69507921d9a6e6d70 else 0) else (if j < 393 then (if j = 392 then 0x803d47454b5d5d6ffd9c51f652a1a0e9166 else 0) else (if j = 393 then 0x803e37fd5446a38ffd5f4f37c29198e7569 else 0)))) else (if j < 397 then (if j < 395 then (if j = 394 then 0x803b18d918571eaffd7055f4c30dabd7d8c else 0) else (if j < 396 then (if j = 395 then 0x803c28310b6bdbaffd824ff84231a8e297d else 0) else (if j = 396 then 0x803bd7f1685c5c7ffd66587492c5aadb989 else 0))) else (if j < 404 then (if j < 403 then (if j = 397 then 0x803e07e1683f647ffd6153f5c30997dcd84 else 0) else (if j = 403 then 0x803bb7ddb553589ffd7753da098599f6d40 else 0)) else (if j < 405 then (if j = 404 then 0x803a8821d94f590ffd495457f9dda6f1152 else 0) else (if j = 405 then 0x803ac7fdc05f119ffda84e1b299daaf2d3f else 0))))) else (if j < 448 then (if j < 412 then (if j < 410 then (if j = 409 then 0x803ac8b1a253d4dffd91509aa9b9a5f0546 else 0) else (if j < 411 then (if j = 410 then 0x803998cdc74f15affd6951586a1db1e9959 else 0) else (if j = 411 then 0x803a48c183640f2ffdcd495bd9edadef940 else 0))) else (if j < 414 then (if j = 412 then 0x803b68758266cd0ffdf8499df981a7f3130 else 0) else (if j < 441 then (if j = 414 then 0x803bb8217268941ffda2509be96598f4544 else 0) else (if j = 441 then 0x8000162e028d1f0842413735f7a9b89e5ac else 0)))) else (if j < 486 then (if j < 452 then (if j = 448 then 0x8000147637c494a8ba28621f3ba9777ee28 else 0) else (if j < 457 then (if j = 452 then 0x80001711fb84e4e57e813734a7d5cd9a5b3 else 0) else (if j = 457 then 0x800014b25cbb16879641655f3b85797ba2f else 0))) else (if j < 737 then (if j < 726 then (if j = 486 then 0x800017fd0fbd1319a663b050a8b9649963b else 0) else (if j = 726 then 0x800014e5aabb9a6b49b165ab87ada9b3558 else 0)) else (if j < 738 then (if j = 737 then 0x800014f61eb1d64bf17b616c380197b6950 else 0) else (if j = 738 then 0x800014826c99d7cbf190656a280d98b655e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 250 oHint uHint (250+k)) 528 5 := by
  decide +kernel


theorem checked : Rows 250 251 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384))) (append_segment (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)) (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))))))

end Row250

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
