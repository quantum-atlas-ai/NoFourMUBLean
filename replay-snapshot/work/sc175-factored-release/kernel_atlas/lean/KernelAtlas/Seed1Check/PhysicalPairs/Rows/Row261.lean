import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row261

private def oHint (j : Nat) : Nat := (if j < 693 then (if j < 604 then (if j < 530 then (if j < 526 then (if j < 525 then (if j = 349 then 0xa6e42acd5a82001897cefc84b5fe1b4e6e2 else 0) else (if j = 525 then 0x51712ffd278c07648b118ee56578f76c76d else 0)) else (if j < 527 then (if j = 526 then 0x512fdffd178d0d539ef592a5159ced74b44 else 0) else (if j < 528 then (if j = 527 then 0x50afeffcc48ccce4cf049225d5d0df6c35d else 0) else (if j = 528 then 0x52305ffd0d890c742efb98a1f61ce16d766 else 0)))) else (if j < 601 then (if j < 599 then (if j = 530 then 0x4b2d7ffcd688cfa45af58b25e5c0d874b60 else 0) else (if j < 600 then (if j = 599 then 0x52f11ffd208e88a48ef692a2a6a0ee6bb4f else 0) else (if j = 600 then 0x4cedfffcf58f0c5442f784681594f677b3a else 0))) else (if j < 602 then (if j = 601 then 0x4eef6ffd008d0e1416e49422b698d27234a else 0) else (if j < 603 then (if j = 602 then 0x4f6f3ffd3c8b49244af28ba2168cf872753 else 0) else (if j = 603 then 0x4b6e5ffd0b894c449ee58ca276c0d771360 else 0))))) else (if j < 635 then (if j < 606 then (if j < 605 then (if j = 604 then 0x4eaf9ffd468f48b44adf8ae1f720f174333 else 0) else (if j = 605 then 0x49eccffcfa8b50e3aedd89a5162cd47b742 else 0)) else (if j < 607 then (if j = 606 then 0x4aed0ffcfc8f4e441ed984660680e47ab27 else 0) else (if j < 633 then (if j = 607 then 0x46ae8ffd288e0da3d6d08961b744c078b53 else 0) else (if j = 633 then 0x6bca4ffc7f6ada1bdd48d492250190d7961 else 0)))) else (if j < 690 then (if j < 688 then (if j = 635 then 0x77896ffc5b66dadc3958e910b4d19ccc952 else 0) else (if j < 689 then (if j = 688 then 0x7d88fffc726c5a1c3537fc8d9431a4c5d70 else 0) else (if j = 689 then 0x750a0ffc94699a1be536e60fa48da4d0568 else 0))) else (if j < 691 then (if j = 690 then 0x794bdffc9c655beb254ed5d4d43dbecbd61 else 0) else (if j < 692 then (if j = 691 then 0x7c89effcab64d9db8d4ce0d1549dc6ccd49 else 0) else (if j = 692 then 0x838c2ffcb35bdc9b1d54e01373f9dac854f else 0)))))) else (if j < 704 then (if j < 698 then (if j < 695 then (if j < 694 then (if j = 693 then 0x824c1ffc75635d0b8155e892443dc4c215d else 0) else (if j = 694 then 0x870bcffc6a685cbb7d50f411c3d5c5ba56e else 0)) else (if j < 696 then (if j = 695 then 0x88cc3ffc995f9d8b3d47f1d2635dd1be170 else 0) else (if j < 697 then (if j = 696 then 0x858b2ffc96629bab6155e912a419d2c1953 else 0) else (if j = 697 then 0x858aaffca8525c8be555e9510499d5c8d2d else 0)))) else (if j < 701 then (if j < 699 then (if j = 698 then 0x8accaffc6a5d9d6b996af051b481d6b9148 else 0) else (if j < 700 then (if j = 699 then 0x8c8e3ffc7f599e6b0978e1559451e8b7148 else 0) else (if j = 700 then 0x8f4e2ffc775d9edb1165f1d2b3d9e1b3565 else 0))) else (if j < 702 then (if j = 701 then 0x8fcf1ffc5862df0ae976eb15141de4abd66 else 0) else (if j < 703 then (if j = 702 then 0x918ceffcad57dd0b2160f212d3a9ebb7554 else 0) else (if j = 703 then 0x8f4e5ffca7511efaf16ee795339de7b855a else 0))))) else (if j < 745 then (if j < 706 then (if j < 705 then (if j = 704 then 0x93cdbffc9d58decb1552fd51c33de3b0d73 else 0) else (if j = 705 then 0x964f8ffca64bdf7ae17fec9433fdfab054b else 0)) else (if j < 712 then (if j = 706 then 0x98514ffc915460aa657eee54b3f9fba3d6c else 0) else (if j < 730 then (if j = 712 then 0x39dd069fff3114a6f698512d065cef8c33c else 0) else (if j = 730 then 0xc258fe6e6504b5d006a1c1ce671eb912f31 else 0)))) else (if j < 748 then (if j < 746 then (if j = 745 then 0x990f9ffcc544200af96ff553a385f3ad95e else 0) else (if j < 747 then (if j = 746 then 0x9bcfbf510b3e207b4d51ffd2931deca9576 else 0) else (if j = 747 then 0x9d123ffced32e1caa585ee14544602a315b else 0))) else (if j < 749 then (if j = 748 then 0x9d915f412538620aed51ffd133b1f1a217e else 0) else (if j < 774 then (if j = 749 then 0x9f11fe15852ca18b7950ffd133e1e89f584 else 0) else (if j = 774 then 0x335e37bfff1f14a60ed2303556650387f36 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 291 then (if j < 282 then (if j < 274 then (if j < 271 then (if j = 270 then 0x8006affde54a21f49daeef60b331d044a85 else 0) else (if j = 271 then 0x80001e8de8402314c215fd654115e93929f else 0)) else (if j < 278 then (if j = 274 then 0x800019b9b9716842badd697115aa5461209 else 0) else (if j < 279 then (if j = 278 then 0x80001995a3686df2d6c067f1b59a615e20b else 0) else (if j = 279 then 0x800019a5af7af2f26a3562b0d5fe5b62e07 else 0)))) else (if j < 285 then (if j < 283 then (if j = 282 then 0x800019fd9b71315162b265b1e57e695d612 else 0) else (if j < 284 then (if j = 283 then 0x800019e9d469af32b26c67f2c5466960dfc else 0) else (if j = 284 then 0x800019a1a18039a26dc65df0e61e6762e05 else 0))) else (if j < 287 then (if j = 285 then 0x80001a159a833a5149e35db0f5ee7761607 else 0) else (if j < 288 then (if j = 287 then 0x80007eb5f94761a4a1fdffe5e0d5e339a9f else 0) else (if j = 288 then 0x80001e46334a2034f5d4fb663135dc3ba91 else 0))))) else (if j < 448 then (if j < 389 then (if j < 347 then (if j = 291 then 0x80001a398d73b392f62267efe5f2635fe08 else 0) else (if j = 347 then 0x800018ed708b9f5a21a3bdd4427a9e77aa4 else 0)) else (if j < 395 then (if j = 389 then 0x803b08c5335f170ff5b87e35f005ded0582 else 0) else (if j < 397 then (if j = 395 then 0x803998811d709a3f419177f7b005dbce58c else 0) else (if j = 397 then 0x803da82d753e638ffd577076e0b1c6d597f else 0)))) else (if j < 481 then (if j < 457 then (if j = 448 then 0x8000143a42c61468a630689feb895f77640 else 0) else (if j < 465 then (if j = 457 then 0x8000147a69bbd6577a4a6cdfeb516273e49 else 0) else (if j = 465 then 0x8037e49610645816e7ff885746a17768ba9 else 0))) else (if j < 486 then (if j = 481 then 0x800017fd1acb1448964bd1cce8715c8764f else 0) else (if j < 496 then (if j = 486 then 0x800017f90cc412b9665dcccc18b9558c654 else 0) else (if j = 496 then 0x8000148615bb56986e5ca627e4b18066e99 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 261 oHint uHint (261+k)) 512 10 := by
  decide +kernel


theorem checked : Rows 261 262 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row261

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
