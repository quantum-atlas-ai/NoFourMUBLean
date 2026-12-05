import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row230

private def oHint (j : Nat) : Nat := (if j < 433 then (if j < 428 then (if j < 425 then (if j < 424 then (if j = 423 then 0x6131fa78b15f6b6e290a941deb92f080001 else 0) else (if j = 424 then 0x5b30aad4af57e8ae612e9c9caaeadf8ac01 else 0)) else (if j < 426 then (if j = 425 then 0x52b01b78aa51e8bea513a71beab2b791401 else 0) else (if j < 427 then (if j = 426 then 0x64f1da385170eaadd155891fbc36f079801 else 0) else (if j = 427 then 0x64b12a880a8069ed91648d219c12df74801 else 0)))) else (if j < 430 then (if j < 429 then (if j = 428 then 0x6b71e9dc1f82a99d7d7785219c7efd6e801 else 0) else (if j = 429 then 0x58f01b10705c68ae4154991d5b36cc8bc01 else 0)) else (if j < 431 then (if j = 430 then 0x58af6b60286c67de195f9d5f5b12ba86401 else 0) else (if j < 432 then (if j = 431 then 0x662fda640185276d55968c618bbada77414 else 0) else (if j = 432 then 0x62708a80017b6a4d6d8887e0fc56cb79011 else 0))))) else (if j < 438 then (if j < 435 then (if j < 434 then (if j = 433 then 0x65f09a38017aa97d6da385e11c86dc7480b else 0) else (if j = 434 then 0x68ae5a240187e8ec81b785a24c1eb271c49 else 0)) else (if j < 436 then (if j = 435 then 0x656cfa700184e78c7dc789e1bb8ea079459 else 0) else (if j < 437 then (if j = 436 then 0x71af694c019d273c19ca7da34c6ad36844c else 0) else (if j = 437 then 0x713099200197e8fc55c278e2cceadc6883c else 0)))) else (if j < 440 then (if j < 439 then (if j = 438 then 0x722d493401a2676b35f07b639c32a769485 else 0) else (if j = 439 then 0x6fee0954019b26dbd9e47ea31c36b96b864 else 0)) else (if j < 613 then (if j = 440 then 0x7871866401c7297a6e216ba4ae02e659042 else 0) else (if j < 614 then (if j = 613 then 0x714f971abbd8001c70ee7423710abcde976 else 0) else (if j = 614 then 0x76107762bbcc801bad3b6fa35186b8d6d8f else 0))))))

private def uHint (j : Nat) : Nat := (if j < 504 then (if j < 326 then (if j < 314 then (if j < 290 then (if j < 267 then (if j = 266 then 0x800019da7188a8743560a6e6c7a27961113 else 0) else (if j < 271 then (if j = 267 then 0x80001a06478aa8f3dd86a76627be7362513 else 0) else (if j = 271 then 0x800018de1c8fa78539a6a5e487c66166d33 else 0))) else (if j < 299 then (if j = 290 then 0x800019861ca024759d53aaa5477e6164531 else 0) else (if j < 305 then (if j = 299 then 0x8000179a4181033a5b16a5e278091a77251 else 0) else (if j = 305 then 0x80001642278343fad352a3a2d7d11379a5f else 0)))) else (if j < 319 then (if j < 316 then (if j = 314 then 0x8037cd95d0681a361e04ffd5a77d418ad5b else 0) else (if j < 317 then (if j = 316 then 0x80389e2d9a615e440e6fffd627ed3d8694c else 0) else (if j = 317 then 0x80385d9192701784ee9bffd627893b8bd53 else 0))) else (if j < 321 then (if j < 320 then (if j = 319 then 0x8038ace9eb6c4d781655ffd4d73d479155a else 0) else (if j = 320 then 0x8038ce09b263d75382ebffd4e7dd418c548 else 0)) else (if j < 322 then (if j = 321 then 0x8039ee65915d5c62dee5ffd588313d8813e else 0) else (if j = 322 then 0x8039adb1866dd543af1dffd587cd3c8d144 else 0))))) else (if j < 443 then (if j < 333 then (if j < 329 then (if j = 326 then 0x803b6e15af65d4428f54ffd53801458c934 else 0) else (if j < 330 then (if j = 329 then 0x80399b51fb7ec16d91c8ffd506b1469656c else 0) else (if j = 330 then 0x8039eb79b384805abeb2ffd546c9469695e else 0))) else (if j < 378 then (if j = 333 then 0x80001715fa8c84cb0b0aa361c80d3575251 else 0) else (if j < 418 then (if j = 378 then 0x803ff4ad2e7fa20c8e645ca9a6edd3bc973 else 0) else (if j = 418 then 0x803abce1bf6c8727befeffd4d771499094d else 0)))) else (if j < 446 then (if j < 444 then (if j = 443 then 0x80001991448427b646306f1147d67793274 else 0) else (if j < 445 then (if j = 444 then 0x800019ad4d9863c6a9f86991782a6f94676 else 0) else (if j = 445 then 0x80001a2d538ee325ba3b6d104806699328e else 0))) else (if j < 457 then (if j < 447 then (if j = 446 then 0x80001939058fe5976a34679267fe6d95679 else 0) else (if j = 447 then 0x800019317886a447220c6e1287ee6c95263 else 0)) else (if j < 503 then (if j = 457 then 0x800018cd6c94a2b6324d6cd168326592a79 else 0) else (if j = 503 then 0x80001934f977aa571e646d9247aa7394276 else 0)))))) else (if j < 695 then (if j < 541 then (if j < 531 then (if j < 505 then (if j = 504 then 0x800018c13e7be617d2446c5377c26996664 else 0) else (if j < 506 then (if j = 505 then 0x800017f92e87a7a7565f6c1307f66f93a63 else 0) else (if j = 506 then 0x800018c169806715c278725167e26c90e76 else 0))) else (if j < 532 then (if j = 531 then 0x800015e6446ae3c8d22a619b8841e098e6f else 0) else (if j < 537 then (if j = 532 then 0x80001699f06ea588364d66dc2851d496a61 else 0) else (if j = 537 then 0x800018aa115bde07b68b609f467a059ae79 else 0)))) else (if j < 658 then (if j < 544 then (if j = 541 then 0x80001725b75f241846b4621e36cdf39b281 else 0) else (if j < 551 then (if j = 544 then 0x800016d19b7726b8be3c6a5be881d796a47 else 0) else (if j = 551 then 0x8000187dd86e1e182e67691de8a1ba93a4c else 0))) else (if j < 692 then (if j < 690 then (if j = 658 then 0x800015ed668b9fcd01b1a320f84e7478d00 else 0) else (if j = 690 then 0x800017519692d71a32488b1128c196a6a5e else 0)) else (if j < 693 then (if j = 692 then 0x80001921339c52ba4a518a0e796d87aa265 else 0) else (if j = 693 then 0x80001a290a929759aa408950696d86a5e5b else 0))))) else (if j < 706 then (if j < 698 then (if j < 696 then (if j = 695 then 0x80001b689ba455b9464b844f1a017ea6a65 else 0) else (if j < 697 then (if j = 696 then 0x800018b5669057896656881138f59ca2e67 else 0) else (if j = 697 then 0x800019295687d5e9ea628990691596a4666 else 0))) else (if j < 700 then (if j < 699 then (if j = 698 then 0x80001b50d98c97a92e5887d0798d88a3a61 else 0) else (if j = 699 then 0x80001b548d9c16e9466c840f898584a6678 else 0)) else (if j < 702 then (if j = 700 then 0x8000cdb401a59678a26b82cefa5d77a4e64 else 0) else (if j = 702 then 0x80001bd88fa45478ae74824eb9d58aa4e79 else 0)))) else (if j < 746 then (if j < 741 then (if j = 706 then 0x800c7ea0019b5a4732777d54d9e1a59624b else 0) else (if j < 742 then (if j = 741 then 0x8000192d55662635231ca12aa5ba3672568 else 0) else (if j = 742 then 0x800019a52447e5b59b91a42b95b2347314e else 0))) else (if j < 751 then (if j < 747 then (if j = 746 then 0x800b9f6c018a59d7628478d3ba05a39965a else 0) else (if j = 747 then 0x800f1f50018d1ab7367b7a1599adb295a4e else 0)) else (if j < 758 then (if j = 751 then 0x80104ffceb491f47023e775879c1be90233 else 0) else (if j = 758 then 0x800019b1675aa2b55f3fa16b65a22b75960 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 230 oHint uHint (230+k)) 544 9 := by
  decide +kernel


theorem checked : Rows 230 231 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row230

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
