import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row256

private def oHint (j : Nat) : Nat := (if j < 694 then (if j < 633 then (if j < 602 then (if j < 599 then (if j < 349 then (if j = 296 then 0x5f18c726da7b1188922e5f122ffd76939a6 else 0) else (if j = 349 then 0xa1a55a897080823893adffcaa45a084befc else 0)) else (if j < 601 then (if j = 599 then 0x4fad4ffcc78a4bd47f2e9a13d990cd77754 else 0) else (if j = 601 then 0x4aec9ffcb48a90a3d71c9a14f97caa7c757 else 0))) else (if j < 604 then (if j < 603 then (if j = 602 then 0x4d2beffcf7868c54072594933994d57c358 else 0) else (if j = 603 then 0x47ebeffcc4884ec44f189394f9a0ae7a36b else 0)) else (if j < 606 then (if j = 604 then 0x4eac0ffcfe8b8ba4170f98925a10d87b339 else 0) else (if j < 607 then (if j = 606 then 0x492a3ffcb08e10b3e70c8d95c9d4bc83b37 else 0) else (if j = 607 then 0x456c2ffce88d5033570595d2da3c9c7e75f else 0))))) else (if j < 689 then (if j < 635 then (if j < 634 then (if j = 633 then 0x7bcc2ffcca5b5d2b3533d4139489d5ca556 else 0) else (if j = 634 then 0x814a4ffcd45a9babb125eb8eb46ddec6154 else 0)) else (if j < 688 then (if j = 635 then 0x858c4ffca45a5d8b7546e253c431dfbf54f else 0) else (if j = 688 then 0x89cbcffcae5f5cfb7d2ef392634de0bb16a else 0))) else (if j < 691 then (if j < 690 then (if j = 689 then 0x828beffccf5b1d2b4929e292e3c9dfc595f else 0) else (if j = 690 then 0x83cd2ffcd9579daacd41d1d713b9e8c5d58 else 0)) else (if j < 692 then (if j = 691 then 0x88cc1ffce2575cab0d3bdd93e3f9fcc2546 else 0) else (if j < 693 then (if j = 692 then 0x8b8d5ffce1501dfae14edbd68341f7c414e else 0) else (if j = 693 then 0x8b0dfffca857decb0551e056737deabbd5b else 0)))))) else (if j < 703 then (if j < 698 then (if j < 696 then (if j < 695 then (if j = 694 then 0x8e8e1ffca15d5e4af54fe796e315eab4d6c else 0) else (if j = 695 then 0x8ecdcffcc8549e7ae949e7d71291e8bb570 else 0)) else (if j < 697 then (if j = 696 then 0x8e0d5ffccc571d5af14de0567371fabb152 else 0) else (if j = 697 then 0x8e4d3ffcc94cde5b4554ded5d3ce00bf933 else 0))) else (if j < 700 then (if j < 699 then (if j = 698 then 0x924f4ffc8c581f3af56ae29743b5feb1d4c else 0) else (if j = 699 then 0x91d05ffca6529f5a9979d3da33c201b314c else 0)) else (if j < 701 then (if j = 700 then 0x93904ffc9656dffa9570e258c315f7b0168 else 0) else (if j < 702 then (if j = 701 then 0x93d1bffc795e9fea4d80d69b538dfea8569 else 0) else (if j = 702 then 0x960f0ffcd2505dfab965e517f2ee02b3d5a else 0))))) else (if j < 745 then (if j < 705 then (if j < 704 then (if j = 703 then 0x930fdffcc54a5f4ab175dbd9d2fdf3b715f else 0) else (if j = 704 then 0x968feffcb9529f7a9964ebd8427df2aed79 else 0)) else (if j < 706 then (if j = 705 then 0x9811fffcb24aa01a5591d81ab36609ad156 else 0) else (if j < 730 then (if j = 706 then 0x98945ffc8e572159919fd05ce3920ca1972 else 0) else (if j = 730 then 0xb354fd72bc006de106d4afe003ca6522f4b else 0)))) else (if j < 747 then (if j < 746 then (if j = 745 then 0x99522ffcca44e04a5d8cddda7311fcab56d else 0) else (if j = 746 then 0x9d112ffcf03ae09add69f098a251edab17c else 0)) else (if j < 748 then (if j = 747 then 0x9a165ffcc641a23971b7c49dc43a129ed6e else 0) else (if j < 749 then (if j = 748 then 0x9cd3effcf13a628a0180e4195329f8a1d87 else 0) else (if j = 749 then 0xa1d2cffd3322a23ae96af6d6c2cdeaa3184 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 457 then (if j < 347 then (if j < 284 then (if j < 279 then (if j < 271 then (if j = 270 then 0x8004effddb42644441cbe06801fde246683 else 0) else (if j < 278 then (if j = 271 then 0x80001e21e63de454c623f4e04265d53cec5 else 0) else (if j = 278 then 0x8000197d72756d3346b686519bbdfe5ee6c else 0))) else (if j < 282 then (if j = 279 then 0x800019917c86b1930a30874f3c39f362a6c else 0) else (if j < 283 then (if j = 282 then 0x800019f9657e3111c6a6898f0c0e015d27a else 0) else (if j = 283 then 0x800019c1a376ee73425d86523b82056225e else 0)))) else (if j < 287 then (if j < 285 then (if j = 284 then 0x8000198d6e8bb7f325c2870dfc75fb61e6d else 0) else (if j < 286 then (if j = 285 then 0x80001a05618fb941e5dc874d5c660c60670 else 0) else (if j = 286 then 0x80001e3e265860e441cef8610239bf40ebb else 0))) else (if j < 289 then (if j < 288 then (if j = 287 then 0x80001e31f546e2a4ba0bf5217225cf3eac0 else 0) else (if j = 288 then 0x80001dbe3049e13515e1f0a152a1c6416b2 else 0)) else (if j < 291 then (if j = 289 then 0x80001e323a4f5ee50dccf7a1b239bc3feb9 else 0) else (if j = 291 then 0x80001a2d5680f31376128e4d9c3dfa5ee71 else 0))))) else (if j < 446 then (if j < 410 then (if j < 398 then (if j = 347 then 0x800018b17e871e1a41c2b513d30a807eaad else 0) else (if j < 409 then (if j = 398 then 0x800098092cd511d8623cffc3582d337da8e else 0) else (if j = 409 then 0x8039291dc452586f51559c001be553d51f1 else 0))) else (if j < 444 then (if j = 410 then 0x80376935e750d94f0d3499c01c0568cd1fd else 0) else (if j < 445 then (if j = 444 then 0x800014ea6dcad4e77a119a4b2e851d63299 else 0) else (if j = 445 then 0x8000158a6db95606fa3a99ccedad2f64a9d else 0)))) else (if j < 449 then (if j < 447 then (if j = 446 then 0x800014ea31bfd5983e3e954dfd9d2368a9e else 0) else (if j < 448 then (if j = 447 then 0x8000154a68b61797921c99ce4d593066a93 else 0) else (if j = 448 then 0x8000140a48d912187e25954c5e85126529b else 0))) else (if j < 455 then (if j < 451 then (if j = 449 then 0x80001745fc9158f38b7b6e99eb0d838ba35 else 0) else (if j = 451 then 0x80001685de989564f38b699bab19758fe26 else 0)) else (if j < 456 then (if j = 455 then 0x800016fe08938c04d7f56c1adae5698fa41 else 0) else (if j = 456 then 0x8000154257c6d1c80231964d5ddd2964e9c else 0)))))) else (if j < 504 then (if j < 479 then (if j < 463 then (if j < 460 then (if j = 457 then 0x8000144a79cd543726439a8bde5518616a4 else 0) else (if j < 462 then (if j = 460 then 0x803753962a6998f6fbffb08858495165fbf else 0) else (if j = 462 then 0x803694ea395a5ac5e7ffaac7f8bd5766fb3 else 0))) else (if j < 465 then (if j = 463 then 0x8036949a246598c657ffae87787d5f67bb1 else 0) else (if j < 477 then (if j = 465 then 0x80384482266518d66fffa84988754d65fc6 else 0) else (if j = 477 then 0x8000186114c5d3491239f844983d2f81a8a else 0)))) else (if j < 484 then (if j < 481 then (if j = 479 then 0x800017a915c7d2197a59fb01f8852883698 else 0) else (if j < 482 then (if j = 481 then 0x80001790f6d752b8b267ff8168a51b7fea1 else 0) else (if j = 482 then 0x800017f0c9c0d6d97e65f20428ad1b8429a else 0))) else (if j < 486 then (if j < 485 then (if j = 484 then 0x800017e0fbb694e9e666eec3e8a52787295 else 0) else (if j = 485 then 0x8000171ce2c655d9767cf601d8dd1a82ea8 else 0)) else (if j < 496 then (if j = 486 then 0x80001774e9cfd149927afa40e8dd17852a0 else 0) else (if j = 496 then 0x8000141616b61718ae7394e386a14973eae else 0))))) else (if j < 562 then (if j < 508 then (if j < 505 then (if j = 504 then 0x8000153636a958684e4a94513c75356c698 else 0) else (if j < 506 then (if j = 505 then 0x800013fa48bb18a7e25a970f5d351c68ea2 else 0) else (if j = 506 then 0x800014b274adda46b661994fdcd12d672a0 else 0))) else (if j < 509 then (if j = 508 then 0x803784e6155fd7170fffae48c81d5a63bcb else 0) else (if j < 553 then (if j = 509 then 0x803964c60a5dd7d74fffa74af8154661be2 else 0) else (if j = 553 then 0x8000182ab79499f681afa2e87666285b9bd else 0)))) else (if j < 570 then (if j < 563 then (if j = 562 then 0x8002bcb15476df95fe27ed001a422747275 else 0) else (if j < 567 then (if j = 563 then 0x80001b75057fa3c6da2bdfc27a4e3246678 else 0) else (if j = 567 then 0x80039cfd80801cc5e5f7efc01a561e48e68 else 0))) else (if j < 573 then (if j < 572 then (if j = 570 then 0x80001b05207f25863639da42ea363f49a72 else 0) else (if j = 572 then 0x80001ba9317da236223fe2819a4a2e47e79 else 0)) else (if j < 710 then (if j = 573 then 0x80015c7d5d866055c5efedc01a6a2b46667 else 0) else (if j = 710 then 0x8033ba563e79df138a6effc698f9be4e25f else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 256 oHint uHint (256+k)) 512 15 := by
  decide +kernel


theorem checked : Rows 256 257 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row256

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
