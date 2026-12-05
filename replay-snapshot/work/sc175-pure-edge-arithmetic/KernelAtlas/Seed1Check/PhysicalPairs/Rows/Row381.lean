import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row381

private def oHint (j : Nat) : Nat := (if j < 640 then (if j < 636 then (if j < 500 then (if j < 498 then (if j = 492 then 0x3d9e1d58e80076f7d65ae7d53af8756762f else 0) else (if j = 498 then 0x3d9e9ced070074d71ea4e0584b70625fe30 else 0)) else (if j < 502 then (if j = 500 then 0x39dbed84af0077c71ea7eb558b604966a31 else 0) else (if j = 502 then 0x419b3bfd000076582a8de3d56aa88b6d625 else 0))) else (if j < 638 then (if j < 637 then (if j = 636 then 0xc29afd19a0a223f9bc017245bc3b376ade0 else 0) else (if j = 637 then 0xc1178e2177a19dfaf40181838bef117b1bc else 0)) else (if j < 639 then (if j = 638 then 0xb8de0b85eea1280914016b4abb373367602 else 0) else (if j = 639 then 0xbd5dbbb1d6a268b9000168897ba34863dff else 0)))) else (if j < 644 then (if j < 642 then (if j < 641 then (if j = 640 then 0xbd1c0cb9afa8613a2c0174882b63326d1e2 else 0) else (if j = 641 then 0xc7598ddd5ba9e0ca5c0175039c5f3a70dd0 else 0)) else (if j < 643 then (if j = 642 then 0xd3189ee934b19c7a60147a401d33686ada5 else 0) else (if j = 643 then 0xcb956f6913aad88b702987801c47248358e else 0))) else (if j < 707 then (if j < 645 then (if j = 644 then 0xce952f990aad543b34758f401c97297f564 else 0) else (if j = 645 then 0xc55c4ce1b3a8a3796c016f465c275f62dde else 0)) else (if j < 708 then (if j = 707 then 0xc9584ead5ca09ecaac017d00fcc32178db9 else 0) else (if j < 709 then (if j = 708 then 0xca548fcd17a2520bb08694801beaf894958 else 0) else (if j = 709 then 0xced74f5100aa598ad45581001ce3207f196 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 759 then (if j < 752 then (if j < 401 then (if j < 400 then (if j = 399 then 0x80001b627d54a278551a98a2656e8f8fd51 else 0) else (if j = 400 then 0x80001b22854ce7480d06982265429c9114c else 0)) else (if j < 486 then (if j = 401 then 0x80001bd2b32ee5e93cef96a1f506859a958 else 0) else (if j = 486 then 0x80001b51d77c59b875a991a046469190957 else 0))) else (if j < 756 then (if j < 754 then (if j = 752 then 0x8000181a448edc1745e999ea47f60d475cc else 0) else (if j = 754 then 0x8000178e8391d957b5d396eaa805f9455e9 else 0)) else (if j < 757 then (if j = 756 then 0x8000180e7e80d7f75228986be805f13fdee else 0) else (if j = 757 then 0x8000188e809856e695e99bab485de3401e2 else 0)))) else (if j < 779 then (if j < 762 then (if j < 761 then (if j = 759 then 0x800018f6798a95661a4398ebe835e13f9f1 else 0) else (if j = 761 then 0x80001862a2915a582155996937e9f24b9ec else 0)) else (if j < 767 then (if j = 762 then 0x800017faa0869738a1ad8fe877c1fd4e211 else 0) else (if j = 767 then 0x800017c6718299a7ce049fab68a998469ec else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0x80001712aa86d4e90de19eac49318940de4 else 0) else (if j = 780 then 0x800018324d8c9ad65a309f2a8875a4489f8 else 0)) else (if j < 782 then (if j = 781 then 0x8000189e608516a76a1fa16ac8b1ac40df1 else 0) else (if j = 782 then 0x8000188e4b9319c6bdf8a0ea58a5af459e8 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 381 oHint uHint (381+k)) 400 2 := by
  decide +kernel


theorem checked : Rows 381 382 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row381

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
