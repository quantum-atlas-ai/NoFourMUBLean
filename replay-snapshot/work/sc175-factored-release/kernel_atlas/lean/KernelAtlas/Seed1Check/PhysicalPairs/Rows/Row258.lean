import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row258

private def oHint (j : Nat) : Nat := (if j < 696 then (if j < 633 then (if j < 603 then (if j < 599 then (if j < 528 then (if j = 349 then 0x9fe42a69718143e7d7c6ffc515921855ed1 else 0) else (if j = 528 then 0x4c6ebffcf0854c43fb359319d774f974b75 else 0)) else (if j < 601 then (if j = 599 then 0x4eaeeffcfc8b48747b2e8e9998050e72f5a else 0) else (if j < 602 then (if j = 601 then 0x4a6dbffce08a4de3e71b901a57f4ee77f58 else 0) else (if j = 602 then 0x4bed5ffd258849040f248898c8191477f5e else 0)))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x472ceffcef87cc04631988da2834ef75f6d else 0) else (if j = 604 then 0x4cad7ffd2e8c48841b108a1858ad127833d else 0)) else (if j < 606 then (if j = 605 then 0x45ab4ffcde89d0d3631283dc77b8eb80f54 else 0) else (if j < 607 then (if j = 606 then 0x47eb2ffcdb8dce13f70a801c781d027ff38 else 0) else (if j = 607 then 0x43ed1ffd128ccd7373048798b8d8dc7b75f else 0))))) else (if j < 690 then (if j < 635 then (if j < 634 then (if j = 633 then 0x764a5ffcc460db3ba525e4cdd441d1d116a else 0) else (if j = 634 then 0x7b882fd8e05ed92c3919ffc70459d7ce969 else 0)) else (if j < 688 then (if j = 635 then 0x8109bffca15d1bac1535fc0c03e9d6c7960 else 0) else (if j < 689 then (if j = 688 then 0x854c1eecde66db8ba131ffcc33a5ddb9d8d else 0) else (if j = 689 then 0x7e49fffccf609b2bc514f84c1389dacc171 else 0)))) else (if j < 693 then (if j < 691 then (if j = 690 then 0x808b9ffcd55d5c2b2930e451c35de6ca16b else 0) else (if j < 692 then (if j = 691 then 0x8509effce55b9aab852bf2cd63b5f6c8d57 else 0) else (if j = 692 then 0x894bcffce254dc8b3d39f050e2edf5c7d5c else 0))) else (if j < 694 then (if j = 693 then 0x888beffca85bdd4b8d39fa0f7325e6c0d6a else 0) else (if j < 695 then (if j = 694 then 0x8c0cdf78b7629cfb653effcfa2f5e6b6984 else 0) else (if j = 695 then 0x8d0c9fa0d75add3b5132ffd07255e9bcd83 else 0)))))) else (if j < 721 then (if j < 701 then (if j < 698 then (if j < 697 then (if j = 696 then 0x8bcafffccd5a1bbb7d37fbcf330df4c0d61 else 0) else (if j = 697 then 0x8c0abffcd34c9cbbe53dfa0e7385f7c613d else 0)) else (if j < 699 then (if j = 698 then 0x904d0fd89b581dbb9555ffcf2379f5b6d5c else 0) else (if j < 700 then (if j = 699 then 0x910e1ffca8535e2b2963efd36351fcb7958 else 0) else (if j = 700 then 0x92ce7fbca8599eab2554ffd112c5f4b2d79 else 0)))) else (if j < 704 then (if j < 702 then (if j = 701 then 0x93cf0ffc7c5e1ecb0d61fa9302fdf7acd76 else 0) else (if j < 703 then (if j = 702 then 0x950d6f94e8539cbb394fffd0c2b1feb656c else 0) else (if j = 703 then 0x930ddffccb4c1e4b3958f893326df5bad69 else 0))) else (if j < 705 then (if j = 704 then 0x948fbee4ef59de5af152ffd172a5f3ac994 else 0) else (if j < 706 then (if j = 705 then 0x994f5ffcc2481eeb156ffc1292d605b215e else 0) else (if j = 706 then 0x9ad14ffca352602a8d71fc9372d205a5d7e else 0))))) else (if j < 736 then (if j < 727 then (if j < 722 then (if j = 721 then 0xb78f9c72f9006c60bf00cc15f3168f147b5 else 0) else (if j = 722 then 0xb951ec2edf006bb16b0cd09373a29414ba3 else 0)) else (if j < 730 then (if j = 727 then 0xc3917d32940470400717dd51931eb707bbc else 0) else (if j < 731 then (if j = 730 then 0xbc94edbab80070c012d9cf93b3ee9c1af6c else 0) else (if j = 731 then 0xbb186dc23400709232d4c413f512a520b2f else 0)))) else (if j < 747 then (if j < 745 then (if j = 736 then 0xc557ac9e6020f0a006f9e0cf33c2c712774 else 0) else (if j < 746 then (if j = 745 then 0x9a503f84ef44df4b1167ffd27295fcad979 else 0) else (if j = 746 then 0x9a11ce2d44469fab1d5affd262a5f5a659a else 0))) else (if j < 748 then (if j = 747 then 0x9e927ffcf632a13abd7ffa52f33e09a5172 else 0) else (if j < 749 then (if j = 748 then 0x9ad35e095d41a0fac55cffd0d341f79f9a5 else 0) else (if j = 749 then 0x9c140d01a93920bb315fffd0c371f39d1a9 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 451 then (if j < 286 then (if j < 279 then (if j < 274 then (if j < 271 then (if j = 270 then 0x80043ffdd743a4045dc6eee3d23dde46e7c else 0) else (if j = 271 then 0x80001dcdde406484ee2af49f11f60143aae else 0)) else (if j < 278 then (if j = 274 then 0x800019b19878e9329edc701be96e4464e55 else 0) else (if j = 278 then 0x80001981846f6ec2d2bd6e5cb94e5161e57 else 0))) else (if j < 283 then (if j < 282 then (if j = 279 then 0x800019999181b3a2762f6bdb29b64a66256 else 0) else (if j = 282 then 0x80001a017878b2b136af6e9b296e5960e64 else 0)) else (if j < 284 then (if j = 283 then 0x800019d1b670f042c25f6d5dc9065764e4a else 0) else (if j < 285 then (if j = 284 then 0x800019998486ba8285ba685ac9de5665e56 else 0) else (if j = 285 then 0x80001a15788afbc139d6681a79ca6564259 else 0))))) else (if j < 347 then (if j < 288 then (if j < 287 then (if j = 286 then 0x80001dee1d59a12465d6fa5fc1a9ed472a3 else 0) else (if j = 287 then 0x80001df1ed48a2e4da11f7a031a1f8446aa else 0)) else (if j < 289 then (if j = 288 then 0x80001d62274ca17535eaf1202229f347a9b else 0) else (if j < 291 then (if j = 289 then 0x80001dfa30509f4525d5fb20719de9456a3 else 0) else (if j = 291 then 0x80001a396a7af4f2f613729999ba5262e59 else 0)))) else (if j < 397 then (if j < 389 then (if j = 347 then 0x800018dd7387de7a49b4c2d1421a9881eb5 else 0) else (if j = 389 then 0x803978953f5e571ffdb66e6b7295d7d75b3 else 0)) else (if j < 448 then (if j = 397 then 0x803b680d833f22cffd575cef0321c1dada4 else 0) else (if j < 449 then (if j = 448 then 0x800014623ccb93489a2f7d123d096c7366c else 0) else (if j = 449 then 0x80001766018ed9838f6f616198b1d38e229 else 0)))))) else (if j < 481 then (if j < 460 then (if j < 455 then (if j < 453 then (if j = 451 then 0x800016a9e49616050f775e22c8cdc49161e else 0) else (if j = 453 then 0x800016de058da4836aeb5a633915e48f601 else 0)) else (if j < 457 then (if j = 455 then 0x800017220d90cc24e3ed6221f86dbd9123a else 0) else (if j = 457 then 0x800014a269c155475a4a83517cd9706fe75 else 0))) else (if j < 463 then (if j < 462 then (if j = 460 then 0x803773ca2869d7c717ffa58987b1906d3a1 else 0) else (if j = 462 then 0x8036a516385ad995ffff9fc9182d956e795 else 0)) else (if j < 465 then (if j = 463 then 0x8036c4ce236617966fffa30897f99c6fb93 else 0) else (if j < 479 then (if j = 465 then 0x803854b2246597a68bff9ccb17c18f6cfa9 else 0) else (if j = 479 then 0x800017c531bed2e97251e90388616d8b66c else 0))))) else (if j < 567 then (if j < 509 then (if j < 486 then (if j = 481 then 0x800017b114cd1368ba5fed42c8896488272 else 0) else (if j = 486 then 0x8000179d06c611d99273e84268c95b8ce73 else 0)) else (if j < 562 then (if j = 509 then 0x803974f6085ed6776bff9c4cb7418b68bc6 else 0) else (if j < 563 then (if j = 562 then 0x80001c794175a175e237dd808a36545065d else 0) else (if j = 563 then 0x80001ae1027f6586de38c905f9ea5b51e5d else 0)))) else (if j < 572 then (if j < 570 then (if j = 567 then 0x80005cd9727ede45ce01e1401a6a4a5224e else 0) else (if j = 570 then 0x80001a81197f67163a48c48639ce685465a else 0)) else (if j < 573 then (if j = 572 then 0x80001b152c7da416264ccb4509ee5753e5e else 0) else (if j < 710 then (if j = 573 then 0x80001c0d5085a235c5ffd8427a3a5751e4a else 0) else (if j = 710 then 0x80344a1e5a7321a37e59ffc04a05d058a47 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 258 oHint uHint (258+k)) 512 13 := by
  decide +kernel


theorem checked : Rows 258 259 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row258

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
