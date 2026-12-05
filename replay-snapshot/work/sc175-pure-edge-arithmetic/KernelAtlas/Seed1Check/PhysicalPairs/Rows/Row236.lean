import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row236

private def oHint (j : Nat) : Nat := (if j < 432 then (if j < 427 then (if j < 425 then (if j < 424 then (if j = 423 then 0x55b23b50ae58271f28fa991b3b3ef089c01 else 0) else (if j = 424 then 0x4e30ebb0ab4ee47f5525a1599abad896c01 else 0)) else (if j < 426 then (if j = 425 then 0x46b08c4c9c4b24bf9d0aac18ca9aae9bc01 else 0) else (if j = 426 then 0x59b19b245369262eb1478d9d6bbef584001 else 0))) else (if j < 429 then (if j < 428 then (if j = 427 then 0x5a30eb60067a65be6957921f8b96e57d801 else 0) else (if j = 428 then 0x61718ab4207be55e5968891f8bff0877001 else 0)) else (if j < 430 then (if j = 429 then 0x4c701c006d54243f214d9d1a6af6c698001 else 0) else (if j < 431 then (if j = 430 then 0x4cef5c3c1c65e3deed58a21cbaceb491001 else 0) else (if j = 431 then 0x5aef6b40017de35e0d8e90df7b3edc81c15 else 0))))) else (if j < 436 then (if j < 434 then (if j < 433 then (if j = 432 then 0x58b01b6c017525ee2d7c8b1efbe2d182812 else 0) else (if j = 433 then 0x5b6ffb240173e4fe419889decc0ee57e80b else 0)) else (if j < 435 then (if j = 434 then 0x60edaadc0183a51d29ad89208ba6ba7904d else 0) else (if j = 435 then 0x5d2c5b30018023ed0dc08cdffb22a381c5c else 0))) else (if j < 438 then (if j < 437 then (if j = 436 then 0x6a2eca040198a38cc1be80e1ebd6e26f04b else 0) else (if j = 437 then 0x68f01a04019264ed11b27c217c4eef70437 else 0)) else (if j < 439 then (if j = 438 then 0x6c2c89e0019f242bb9e67e629b9eb66f485 else 0) else (if j < 440 then (if j = 439 then 0x686d3a100196634c71db81e1bbaac772c63 else 0) else (if j = 440 then 0x6fb0d74801c2a55b2a0d72e35d130562c2e else 0))))))

private def uHint (j : Nat) : Nat := (if j < 532 then (if j < 443 then (if j < 316 then (if j < 293 then (if j < 267 then (if j = 266 then 0x800019b67783a854656e8f2668ce785b145 else 0) else (if j = 267 then 0x800019ea4b8668d4059290e5a8e2735c945 else 0)) else (if j < 299 then (if j = 293 then 0x800017921d824a99fad79b22b8fd196fa58 else 0) else (if j < 305 then (if j = 299 then 0x800017824e82833a63079a22f91d066e669 else 0) else (if j = 305 then 0x800016223584840adf4497a358e90070e77 else 0)))) else (if j < 326 then (if j < 321 then (if j = 316 then 0x803b8f19825a6023726effd36990fd7dd73 else 0) else (if j < 322 then (if j = 321 then 0x803d6f7172555d91e30bffd2aa00f87e963 else 0) else (if j = 322 then 0x803d8ec56267d552ab52ffd289bcf083d6a else 0))) else (if j < 333 then (if j = 326 then 0x803faf41935e93814f9dffd20a00fb83158 else 0) else (if j < 378 then (if j = 333 then 0x800016fa078e44cb1ef997a25921236c269 else 0) else (if j = 378 then 0x803ff5a10e7662fca2565629374defbc562 else 0))))) else (if j < 457 then (if j < 445 then (if j < 444 then (if j = 443 then 0x800019953a89e6e6423056d2895a62866aa else 0) else (if j = 444 then 0x800019b5429da2d6a1fc5152b9a25d87aac else 0)) else (if j < 446 then (if j = 445 then 0x80001a314a94a225b63d5511a9865385ec5 else 0) else (if j < 447 then (if j = 446 then 0x80001944f795a4b762364f1379765b88eb0 else 0) else (if j = 447 then 0x800019456e8be367160d5693995e5888a99 else 0)))) else (if j < 505 then (if j < 503 then (if j = 457 then 0x800018dd609a61e6264f545299aa5385eb1 else 0) else (if j < 504 then (if j = 503 then 0x8000193ce97da99722655513692a5f876ad else 0) else (if j = 504 then 0x800018d92f81a547ca4554d45932568a29b else 0))) else (if j < 506 then (if j = 505 then 0x800018091d8da6e74e605413f9665e8729b else 0) else (if j < 531 then (if j = 506 then 0x800018c95c862655be785a92895658846ad else 0) else (if j = 531 then 0x800015fa60666308b62e4b1ce949d690a9d else 0)))))) else (if j < 696 then (if j < 578 then (if j < 541 then (if j < 537 then (if j = 532 then 0x800016ae0e6a64d8124e509d7955cc8e28f else 0) else (if j = 537 then 0x8000186e1c571d281a9848e0b80dd893ea7 else 0)) else (if j < 544 then (if j = 541 then 0x800016d5bd59e3a8b2c4491fc871c4932b3 else 0) else (if j < 551 then (if j = 544 then 0x800016e1b972e618a23d591d0925d590a6d else 0) else (if j = 551 then 0x8000188df46a9d381668535f19a1b18ba7a else 0)))) else (if j < 692 then (if j < 658 then (if j = 578 then 0x80001765fd93663955278f2099aa237894e else 0) else (if j < 690 then (if j = 658 then 0x800015f9778c9fbcb9ad95dfe90a687612b else 0) else (if j = 690 then 0x80001821589956f9fa4a7a91aa656c9fe77 else 0))) else (if j < 693 then (if j = 692 then 0x800019f4f2a2d2c9fa59790f1b195aa2e7f else 0) else (if j < 695 then (if j = 693 then 0x80001b00be9c172966457950fb195a9ea73 else 0) else (if j = 695 then 0x80001c6053a955a8f259744faba54f9f281 else 0))))) else (if j < 702 then (if j < 699 then (if j < 697 then (if j = 696 then 0x800019a91c9957091a5b78119aa16f9c27f else 0) else (if j < 698 then (if j = 697 then 0x800019e91192d599aa637d10da816d9f276 else 0) else (if j = 698 then 0x80001c287f9b5728ea5d7850fb3d5a9c677 else 0))) else (if j < 700 then (if j = 699 then 0x80001c6834a69678f67373cffb39549fa92 else 0) else (if j < 701 then (if j = 700 then 0x80058db401a817c83a6875920b696298e6c else 0) else (if j = 701 then 0x8006cddc01a559e7d2607513eaf97194e6c else 0)))) else (if j < 746 then (if j < 706 then (if j = 702 then 0x80001cf43fabd3f84e81720f2b89599de94 else 0) else (if j < 742 then (if j = 706 then 0x800ede9c019d5ac7067674965aa5928f254 else 0) else (if j = 742 then 0x80001979174d25e5a38f90a9f6ee4169d7e else 0))) else (if j < 747 then (if j = 746 then 0x800d3fa401885a372e856e953aed8a92668 else 0) else (if j < 751 then (if j = 747 then 0x8010cf5c018ddb070e7a7196ea719e8f658 else 0) else (if j = 751 then 0x8011dffcf1489f86de3d6fd9ba61ae8a63c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 236 oHint uHint (236+k)) 544 3 := by
  decide +kernel


theorem checked : Rows 236 237 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row236

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
