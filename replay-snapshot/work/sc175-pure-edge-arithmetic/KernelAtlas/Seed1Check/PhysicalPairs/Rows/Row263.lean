import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row263

private def oHint (j : Nat) : Nat := (if j < 698 then (if j < 635 then (if j < 604 then (if j < 601 then (if j < 599 then (if j = 352 then 0xa064d95da085c8bb8e89ffc9c4821c502da else 0) else (if j = 599 then 0x566f0ffcfa85cb14b311b35ae6191867f4c else 0)) else (if j < 602 then (if j = 601 then 0x516e3ffce5858fa42afeb19bb628f56db4d else 0) else (if j < 603 then (if j = 602 then 0x532d8ffd20828b846306ab9a66311d6db50 else 0) else (if j = 603 then 0x4e6d6ffcf5828df4aaf9a75c0670f76d35f else 0)))) else (if j < 607 then (if j < 606 then (if j = 604 then 0x52eddffd29864ac46af7a99af6a9186f330 else 0) else (if j = 606 then 0x4e2bbffcde880fc44af2a49e56090975b2b else 0)) else (if j < 633 then (if j = 607 then 0x4a2dbffd1686cf13dae7a29bb6fce073f51 else 0) else (if j < 634 then (if j = 633 then 0x70ccaffca8681bfb253bd992e405cfcc16b else 0) else (if j = 634 then 0x750a6ffcb9679a1b9d2df24d2401d6c9d69 else 0))))) else (if j < 692 then (if j < 689 then (if j < 688 then (if j = 635 then 0x7b4c3ffc84665c8b614ceb91e3bdddc1562 else 0) else (if j = 688 then 0x800bbffc956b5c0b5931fe0f5305e3bb97e else 0)) else (if j < 690 then (if j = 689 then 0x788c4ffcb3675c1b292ee991037dddc6573 else 0) else (if j < 691 then (if j = 690 then 0x7a8dbffcbc635cda994bd755c375e7c4d6e else 0) else (if j = 691 then 0x7e8c5ffcc863db7ad945e31283adf8c355a else 0)))) else (if j < 695 then (if j < 693 then (if j = 692 then 0x82cdbffcca5add4aa555e2147329f9c2561 else 0) else (if j < 694 then (if j = 693 then 0x82ce0ffc8f62de1ae553e993e349efbb16c else 0) else (if j = 694 then 0x868dfffc89681daac951f39382ddf1b397f else 0))) else (if j < 696 then (if j = 695 then 0x870ddffcb45e9dfab54bf353627df1b8d83 else 0) else (if j < 697 then (if j = 696 then 0x854d6ffcb4621c8ab954e8d4033dfbba965 else 0) else (if j = 697 then 0x85cccffcba549d9b3d54e8d2a3b5fec1142 else 0)))))) else (if j < 722 then (if j < 703 then (if j < 700 then (if j < 699 then (if j = 698 then 0x8acecffc7a60de7ae56aef13e37602b1d5b else 0) else (if j = 699 then 0x8b0ffffc945b1eca797bdf17438606b215c else 0)) else (if j < 701 then (if j = 700 then 0x8d4fdffc865f5f6a7d6cf0d4b2ea01ae178 else 0) else (if j < 702 then (if j = 701 then 0x8dd12ffc68665f7a397ee617a33a07a6978 else 0) else (if j = 702 then 0x8eceaffcc4589d5a8d67f19412da08b256b else 0)))) else (if j < 705 then (if j < 704 then (if j = 703 then 0x8c4faffcbc511eea8d74e915e2ddfdb4971 else 0) else (if j = 704 then 0x90cf4ffcb3599f0a855bfe92d259ffac58a else 0)) else (if j < 706 then (if j = 705 then 0x93110ffcb14edf8a5d89eb15c33211abd64 else 0) else (if j < 712 then (if j = 706 then 0x94d31ffc915a20d9b190e8d7532e159f582 else 0) else (if j = 712 then 0x36def73fff2b14c66aa7546a267d0985f50 else 0))))) else (if j < 745 then (if j < 730 then (if j < 727 then (if j = 722 then 0xb311ec0af2006b51caf0ced164728911fae else 0) else (if j = 727 then 0xbed12d4ead0070b02af8de0f03eab300fcf else 0)) else (if j < 731 then (if j = 730 then 0xb6952daec80070c076b2ce51a4de9019769 else 0) else (if j < 736 then (if j = 731 then 0xb8185dd23b0070d25ebbc41305a2a11d72c else 0) else (if j = 736 then 0xc3570cca6e1e312006e5e2cd943ecb09b84 else 0)))) else (if j < 748 then (if j < 746 then (if j = 745 then 0x9550cffcd7455fea8977f8d3b2be08a997a else 0) else (if j < 747 then (if j = 746 then 0x9611fe714743e04abd5fffd172e1ffa1da2 else 0) else (if j = 747 then 0x99537ffcf63621ca2590f054339e149f179 else 0))) else (if j < 749 then (if j = 748 then 0x97938e41663ee1ba655dffcfd382019a5ae else 0) else (if j < 774 then (if j = 749 then 0x97d49c5ddd39a12ae95dffce4411f995dbf else 0) else (if j = 774 then 0x2fdf7817ff19d415dae538f166a50f8234b else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 479 then (if j < 347 then (if j < 285 then (if j < 271 then (if j = 270 then 0x8008bffde143a3f47db4fb209219eb41291 else 0) else (if j < 282 then (if j = 271 then 0x80083d49e94ca3155a0affdee1a601406a2 else 0) else (if j = 282 then 0x80001a1588747121baa295e0b66a5757e52 else 0))) else (if j < 287 then (if j = 285 then 0x80001a2186853911c5e48ce076ca615be46 else 0) else (if j < 288 then (if j = 287 then 0x8008dd61f950629535f8ffdf817dff41e9e else 0) else (if j = 288 then 0x8007fd4e1d51613571dcffdf51bdf742298 else 0)))) else (if j < 455 then (if j < 389 then (if j = 347 then 0x8000198d5895df198d8ff38c10ceb9686d9 else 0) else (if j < 398 then (if j = 389 then 0x803a48d1445e563ffdb4a46aa029e6c91a9 else 0) else (if j = 398 then 0x8003a83946ce92c84228ffc1c8496d7a672 else 0))) else (if j < 465 then (if j = 455 then 0x80001716078e4dc55bca966345a5b581647 else 0) else (if j < 477 then (if j = 465 then 0x8038448225651736d3ffae0c76bd7f61bcb else 0) else (if j = 477 then 0x800168812bc49378e625ffc25819647d674 else 0))))) else (if j < 496 then (if j < 484 then (if j < 481 then (if j = 479 then 0x8001c7ed2dc552893a41ffc038695f7f680 else 0) else (if j < 482 then (if j = 481 then 0x800287d11cd05398864affc068995a7c682 else 0) else (if j = 482 then 0x8000181ce1c116894e4ffd01a85d4d7fa89 else 0))) else (if j < 485 then (if j = 484 then 0x800018110db7d4b9b250f941a8515882a85 else 0) else (if j < 486 then (if j = 485 then 0x8001176cfdc495d93663fc0018a9517f291 else 0) else (if j = 486 then 0x800267b911c952594a5af90018e55381683 else 0)))) else (if j < 573 then (if j < 562 then (if j = 496 then 0x8000149e17bad6c85a59baa3c43d8b626ab else 0) else (if j < 570 then (if j = 562 then 0x80016ca54376e0c5e62fe4801a66424a267 else 0) else (if j = 570 then 0x80001af51a7ea616363dd38469e65b4c263 else 0))) else (if j < 710 then (if j = 573 then 0x80001c714d85a175b9f8e4410a5e4a49a56 else 0) else (if j < 778 then (if j = 710 then 0x8036ca026572a162f27cfdc01a99a655664 else 0) else (if j = 778 then 0x803e05fd4ea27ff4758d5d9ba7ef8a6c598 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 263 oHint uHint (263+k)) 512 8 := by
  decide +kernel


theorem checked : Rows 263 264 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row263

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
