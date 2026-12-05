import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row408

private def oHint (j : Nat) : Nat := (if j < 663 then (if j < 659 then (if j < 454 then (if j < 453 then (if j = 442 then 0x34d1b287c266e4f84da1146d836bff9a984 else 0) else (if j = 453 then 0x3b90d3c79a596b063dd311ebd477ff8a1ad else 0)) else (if j < 455 then (if j = 454 then 0x374d936be753e59769bc006d53ebed9ddbf else 0) else (if j = 455 then 0x3d4cd313ff582567e98e016b33e3eea6dbb else 0))) else (if j < 661 then (if j < 660 then (if j = 659 then 0xf4e77f3609055a4eecaef1ca7744abffd32 else 0) else (if j = 660 then 0xe8a70e5637005d6e48c5e4c9a830b4e918d else 0)) else (if j < 662 then (if j = 661 then 0xfae85f35fc0059ded8dcf647d7f480fd957 else 0) else (if j = 662 then 0xf1a82ed61a0a161ea0f9ffccf6c0baf510b else 0)))) else (if j < 667 then (if j < 665 then (if j < 664 then (if j = 663 then 0xf6a6ffc9e11055fe40f6f4cb6730e7ffcdd else 0) else (if j = 664 then 0xf0278eaa260058ee98f4f88ae780a5ef948 else 0)) else (if j < 666 then (if j = 665 then 0xefaa8e3e5708d94f2891ffcb66c09ef1d4f else 0) else (if j = 666 then 0xf7a98fa63904d5eee0aeffc9471cd9fa8fd else 0))) else (if j < 669 then (if j < 668 then (if j = 667 then 0xef295eb25700589ea0c6fb0917a4bee9952 else 0) else (if j = 668 then 0xf96adf164502dbff7845f7c657849dffd5e else 0)) else (if j < 670 then (if j = 669 then 0xfc29bf85ed0dd5de5500fe898760b4ffcfc else 0) else (if j < 671 then (if j = 670 then 0xe6aa9e35d337511c6d93ffce76c4c7e8513 else 0) else (if j = 671 then 0xfba9ddf9c51d9b5db120ffc507f48cf9160 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 527 then (if j < 466 then (if j < 438 then (if j < 433 then (if j < 431 then (if j = 428 then 0x800019b66f5ee308396c8e6055b62f985c6 else 0) else (if j = 431 then 0x800019a214686388c57b8adfb5c644995c1 else 0)) else (if j < 436 then (if j = 433 then 0x800019fa3c4e226981898adf95ce2d9f5c3 else 0) else (if j < 437 then (if j = 436 then 0x800019f1da835e582da88c1fc61243919c3 else 0) else (if j = 437 then 0x800019ddec7a5d39518a891fa5ee4496dc6 else 0)))) else (if j < 448 then (if j < 439 then (if j = 438 then 0x80001aa95e939c88b5ae8adf761a6090daf else 0) else (if j < 444 then (if j = 439 then 0x800019e9b979ded8c5c58a1f46323f95dc0 else 0) else (if j = 444 then 0x8000157e96bbd518ada549a4d6bad682df7 else 0))) else (if j < 456 then (if j = 448 then 0x800014a27fcb11b9adaf46a4d6b6e5835f5 else 0) else (if j < 457 then (if j = 456 then 0x800015c293bb9018d5dd46a516dacf835fc else 0) else (if j = 457 then 0x800014eababc12e801f0462566fad47f9f9 else 0))))) else (if j < 473 then (if j < 470 then (if j < 468 then (if j = 466 then 0x800017825090e5770d757d234a363e529c6 else 0) else (if j < 469 then (if j = 468 then 0x800017921d99261815387da32a7a3a4e9c8 else 0) else (if j = 469 then 0x800017da44996227a9577e62da562c531d0 else 0))) else (if j < 471 then (if j = 470 then 0x800016ce5b8a22783d987a6479fa3c565bb else 0) else (if j < 472 then (if j = 471 then 0x800016a27a98e2c8154e79e4da4a3452dbb else 0) else (if j = 472 then 0x800017561b97231951337c643a4e33509c6 else 0)))) else (if j < 476 then (if j < 474 then (if j = 473 then 0x80001612338de6a9216579a51a2a4d511ac else 0) else (if j < 475 then (if j = 474 then 0x800016c651a1e398fd037ae4aa8a2f4f1be else 0) else (if j = 475 then 0x8000157665932479296777a5ba3a41539a7 else 0))) else (if j < 523 then (if j = 476 then 0x800016ca3a956308597e7b63fa3a3656db5 else 0) else (if j < 524 then (if j = 523 then 0x800012ef6c8e99fb15375fd3aaa9698e313 else 0) else (if j = 524 then 0x8000126f98a6db8a40e458d41b05748bb11 else 0)))))) else (if j < 602 then (if j < 552 then (if j < 530 then (if j < 528 then (if j = 527 then 0x8000143301931b2a894e6053ca897491afd else 0) else (if j < 529 then (if j = 528 then 0x800014d6e88b9b6a157363145a69768eef7 else 0) else (if j = 529 then 0x80001452fb9c1fd9791d5bd57abd7d8c2f6 else 0))) else (if j < 545 then (if j = 530 then 0x800013b2d09a1e49998961553a85748eaf1 else 0) else (if j < 548 then (if j = 545 then 0x80364948c9579f8777a86393b8a918833ff else 0) else (if j = 548 then 0x80369ac8d2579bb6a7b061d428811685bff else 0)))) else (if j < 568 then (if j < 553 then (if j = 552 then 0x80365ac8d64f9b66e7c35ed458a518847ff else 0) else (if j < 567 then (if j = 553 then 0x8036eb90ba5b5786d7c15fd4a8511e85fff else 0) else (if j = 567 then 0x8035e683ff8a960681376a3816ae545617d else 0))) else (if j < 574 then (if j = 568 then 0x80361643ff8917b679356cf8b6a23854190 else 0) else (if j < 599 then (if j = 574 then 0x8036b5f3ff8d1915bd536a39967e4d57571 else 0) else (if j = 599 then 0x8000158edd91583a256a63138a697f912f2 else 0))))) else (if j < 761 then (if j < 757 then (if j < 754 then (if j = 602 then 0x8000150ed09598998da264d40a617c8faee else 0) else (if j < 756 then (if j = 754 then 0x800017169a8fd5480e0d8366e8b1c44be67 else 0) else (if j = 756 then 0x800017aa90811537be4084e7085dcf4ba69 else 0))) else (if j < 758 then (if j = 757 then 0x800018529393d3b6ca1e85a6c861da4a262 else 0) else (if j < 759 then (if j = 758 then 0x800018fe608a5455fe738865d805e34ce68 else 0) else (if j = 759 then 0x800018d2858693866a5a892747f9e14c257 else 0)))) else (if j < 767 then (if j < 762 then (if j = 761 then 0x800017eeaa901557bdd884e72879d74ba59 else 0) else (if j < 766 then (if j = 762 then 0x8000174eae8952d8960a8627f89dc84ae50 else 0) else (if j = 766 then 0x80001706647a5999eddc802417d2445ea0b else 0))) else (if j < 781 then (if j = 767 then 0x8000170e43855ed9859582e387b244679eb else 0) else (if j < 782 then (if j = 781 then 0x800017b639885b992db584a337fe3b619fa else 0) else (if j = 782 then 0x8000178a13965f88cd888622b80a39679e0 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 408 oHint uHint (408+k)) 368 7 := by
  decide +kernel


theorem checked : Rows 408 409 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row408

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
