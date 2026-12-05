import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row260

private def oHint (j : Nat) : Nat := (if j < 700 then (if j < 688 then (if j < 604 then (if j < 601 then (if j < 352 then (if j = 351 then 0x97a4ca419e7c1047570effcde485fa4dac8 else 0) else (if j < 354 then (if j = 352 then 0x9ba518ddb4860a8bf65effcf83ba144aecd else 0) else (if j = 354 then 0x9d65e941cb7f8eabf206ffd2c31618496c5 else 0))) else (if j < 602 then (if j = 601 then 0x4f6daffcbf83cf842b2cbc51d7acf769f6c else 0) else (if j < 603 then (if j = 602 then 0x51ecbffd01808b445f31b75007d12169b6c else 0) else (if j = 603 then 0x4c2d2ffcd081cd949f27b0529800f669b7e else 0)))) else (if j < 633 then (if j < 606 then (if j = 604 then 0x532caffd0684ca947b1eb6504845216af4a else 0) else (if j < 607 then (if j = 606 then 0x4d2b1ffcb6880fa43f1cb052b7e10c71b4f else 0) else (if j = 607 then 0x496d3ffcf1860f03b716ad51789ce56ff6d else 0))) else (if j < 634 then (if j = 633 then 0x744d2ffcc8655cbab534d912f3d1e0c9173 else 0) else (if j < 635 then (if j = 634 then 0x794b2ffcda64db4b1125f34d93b1eac4571 else 0) else (if j = 635 then 0x7dccfffca2649d2ae947ea92c371ebbd56c else 0))))) else (if j < 694 then (if j < 691 then (if j < 689 then (if j = 688 then 0x820c7ffcaf6a5cbadd2efdd14285efb7983 else 0) else (if j < 690 then (if j = 689 then 0x7b0ccffccf655ccabd2ae9922315ebc3578 else 0) else (if j = 690 then 0x7c4e1ffcd7615d3a4547d616a31df2c3d73 else 0))) else (if j < 692 then (if j = 691 then 0x810cdffce461dc1a7140e2d3435604c0962 else 0) else (if j < 693 then (if j = 692 then 0x840e0ffce0595d7a6152e2d5a2a9ffc1567 else 0) else (if j = 693 then 0x83ce9ffca3625e6a8953e855b2cdf6b8d73 else 0)))) else (if j < 697 then (if j < 695 then (if j = 694 then 0x874eaffc9c681dfa6552f1160259f8b1583 else 0) else (if j < 696 then (if j = 695 then 0x874e4ffcc75e5e2a614cf315a1e5f5b7587 else 0) else (if j = 696 then 0x864dfffccc615cea5553e755b2ce03b896c else 0))) else (if j < 698 then (if j = 697 then 0x86cd8ffcca559ddad556e694933a04be94c else 0) else (if j < 699 then (if j = 698 then 0x8b8f8ffc86625eca7d6cec9652f608ae964 else 0) else (if j = 699 then 0x8b10affc9f5c9eea217fdb19931a0ab0165 else 0)))))) else (if j < 728 then (if j < 712 then (if j < 703 then (if j < 701 then (if j = 700 then 0x8d108ffc8e611f8a2173ed97c25a05ab97e else 0) else (if j < 702 then (if j = 701 then 0x8d521ffc6a6a1f89cd87de5b32ce0ca457e else 0) else (if j = 702 then 0x8ecf4ffcd3599d7a2d6af016824a0bb0572 else 0))) else (if j < 704 then (if j = 703 then 0x8c101ffcc5525eea4178e8181255ffb2d78 else 0) else (if j < 705 then (if j = 704 then 0x900ffffcb95bdf1a2163fc9611ba01a9990 else 0) else (if j = 705 then 0x9211effcae535f89f594e55932b213a916e else 0)))) else (if j < 722 then (if j < 720 then (if j = 712 then 0x359f07b7ff24d3d63ebc5760b85d0e7e37e else 0) else (if j < 721 then (if j = 720 then 0xa7cbeabf3a0aa541cf2ddb1b517e6a00fff else 0) else (if j = 721 then 0xa88ddb8f3a006801b6fed59da1d26008fc4 else 0))) else (if j < 725 then (if j = 722 then 0xa9d01b5b1b0067426f09d61b926e650bbad else 0) else (if j < 727 then (if j = 725 then 0xaccd6aceee2128210b1fe81a212677007e7 else 0) else (if j = 727 then 0xb1900c2ad206eb615b09e31aa1f67e007b6 else 0))))) else (if j < 735 then (if j < 732 then (if j < 730 then (if j = 728 then 0xb14f6b2adf15e7c1af21e45bc14a82007c9 else 0) else (if j < 731 then (if j = 730 then 0xaf12ecf2ed006c9112d6d99b82a2700f377 else 0) else (if j = 731 then 0xaf567d1e69006cd302d0cbdb03fa7c17336 else 0))) else (if j < 733 then (if j = 732 then 0xb08fba3eea2a26214b31ef58112a87007dc else 0) else (if j < 734 then (if j = 733 then 0xb491eb6ad5106911a321e95911da8c007b2 else 0) else (if j = 734 then 0xb5926a728932e9e19f13f156d1ca9a007ac else 0)))) else (if j < 745 then (if j < 736 then (if j = 735 then 0xb893da42a039a8515318f856c156a1007a8 else 0) else (if j < 740 then (if j = 736 then 0xba147c46a117ecb0bb03ee5851f29f0078e else 0) else (if j = 740 then 0xbdd78a3e364aecd192e8f9d3824ec300775 else 0))) else (if j < 746 then (if j = 745 then 0x93d1bffcd14a5fea1986f457224208a5d85 else 0) else (if j < 774 then (if j = 746 then 0x9492de694148e04a556cffd40269fc9d1ad else 0) else (if j = 774 then 0x2f1f486bff1412b5e2f93d6548f91179b84 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 470 then (if j < 398 then (if j < 291 then (if j < 283 then (if j < 279 then (if j = 278 then 0x800019c16c6faec2b2cdac0de9d6304baa2 else 0) else (if j < 282 then (if j = 279 then 0x800019c97d81b3626a40aa8c8a2a284faa1 else 0) else (if j = 282 then 0x80001a3d6278f2c126bbb34ae9f63647eb7 else 0))) else (if j < 284 then (if j = 283 then 0x80001a01a1717012aa72aacf297e384ee94 else 0) else (if j < 285 then (if j = 284 then 0x800019c56f8679e28dcda94bea42334eaa4 else 0) else (if j = 285 then 0x80001a4d628abb8135e5ab8aaa42424c6aa else 0)))) else (if j < 386 then (if j < 384 then (if j = 291 then 0x80001a69547af4d2ea25b24aca322f4baa7 else 0) else (if j < 385 then (if j = 384 then 0x803ff60a105e17666be08497f6b98b53be6 else 0) else (if j = 385 then 0x803ff71a48628fa5e7ef7a9bb62dab557ce else 0))) else (if j < 390 then (if j < 388 then (if j = 386 then 0x803ff5265061d137d7d38f56c6719e507dc else 0) else (if j = 388 then 0x803ff561c8675189d7b39492c7498a4cff4 else 0)) else (if j < 394 then (if j = 390 then 0x8038f8e97d461d8ffd61ad5bd329c2c2dee else 0) else (if j = 394 then 0x8038594135579c5ffd619f2142a5cdc3de4 else 0))))) else (if j < 462 then (if j < 448 then (if j < 444 then (if j = 398 then 0x8009a8056fbe95981e28ffc4a7d58270277 else 0) else (if j < 446 then (if j = 444 then 0x8000151671c515177a19a906fe11405d2b2 else 0) else (if j = 446 then 0x8000151635ba15b83a46a38aecf549626b2 else 0))) else (if j < 457 then (if j < 456 then (if j = 448 then 0x800014264fd392087e30a048be31345feb2 else 0) else (if j = 456 then 0x800015625ec111b7fe3ca409cd654a5f2b3 else 0)) else (if j < 460 then (if j = 457 then 0x8000146681c7d417224ea9c77df1385b6be else 0) else (if j = 460 then 0x8037b3aa2c68579743ffd1c4972d7d56bcb else 0)))) else (if j < 465 then (if j < 463 then (if j = 462 then 0x8036d4fe3b59196633ffc98457c180593bd else 0) else (if j < 464 then (if j = 463 then 0x8036e4b2276457669bffcd83c7898759fbb else 0) else (if j = 464 then 0x8038143e2a601926d7ffcd45174d74557da else 0))) else (if j < 467 then (if j < 466 then (if j = 465 then 0x803894962763d776bbffc90617457c56bd1 else 0) else (if j = 466 then 0x803f25de726f1214d7ff83dcc589ae57bb8 else 0)) else (if j < 469 then (if j = 467 then 0x803ff60df86c8f17cfeb8fd6e6659f507da else 0) else (if j = 469 then 0x803ff662547b477703eb8a5b2579be517c5 else 0)))))) else (if j < 562 then (if j < 485 then (if j < 481 then (if j < 477 then (if j = 470 then 0x803f9576756b4ac747ff9198f5c5b851fbc else 0) else (if j < 479 then (if j = 477 then 0x8007e84d58b55638aa27ffc4b7c17c72a79 else 0) else (if j = 479 then 0x800877bd5cb61588f23effc317fd7874282 else 0))) else (if j < 482 then (if j = 481 then 0x800927ad4abf56485648ffc328257371a84 else 0) else (if j < 484 then (if j = 482 then 0x8006a7f116b398b9024dffc33811677428c else 0) else (if j = 484 then 0x8005d7e137acd6d96250ffc298056b76e8b else 0)))) else (if j < 499 then (if j < 486 then (if j = 485 then 0x800767492eb71818f25effc1f8496973e92 else 0) else (if j < 496 then (if j = 486 then 0x8007e79138bc54a90a5bffc1c85d6776288 else 0) else (if j = 496 then 0x8000148620ba15f84e69c45fc4e17e5cac1 else 0))) else (if j < 508 then (if j < 505 then (if j = 499 then 0x800014eddfad17793272b760f50982646b5 else 0) else (if j = 505 then 0x800014224fb598a7da63a68c1c8942622b7 else 0)) else (if j < 509 then (if j = 508 then 0x8037f4fa185ed57767ffd04536e988543d7 else 0) else (if j = 509 then 0x8039d4d60b5d1637a7ffcac796b17b50fef else 0))))) else (if j < 571 then (if j < 565 then (if j < 563 then (if j = 562 then 0x8008cbe96275e0565a2df44019d2274527c else 0) else (if j < 564 then (if j = 563 then 0x80051b11107d6416fe32f0c019ee373f689 else 0) else (if j = 564 then 0x8005baed4372e426aa46ed8019d63843a89 else 0))) else (if j < 569 then (if j < 567 then (if j = 565 then 0x80059b314d7e6326a20ff18019e2364267d else 0) else (if j = 567 then 0x8008fc3d897dddb63a03f70019de1f46672 else 0)) else (if j < 570 then (if j = 569 then 0x80055b6d58816056ba10f40019ea2a4267e else 0) else (if j = 570 then 0x8004babd267ca5967240ed4019da4341a85 else 0)))) else (if j < 710 then (if j < 572 then (if j = 571 then 0x80031add31886396be0af1c019fa393f67f else 0) else (if j < 573 then (if j = 572 then 0x8005cb313c7b62a66a41f0c019de3242a86 else 0) else (if j = 573 then 0x80074bc1698320e629fdf64019da2d43672 else 0))) else (if j < 778 then (if j < 766 then (if j = 710 then 0x803079b242809d53d681ffc5a8c9c64fa6e else 0) else (if j = 766 then 0x803ff51d969eff3788d58b415b577c4f231 else 0)) else (if j < 779 then (if j = 778 then 0x803ea61952a3bff46d8171477b636a5ca0f else 0) else (if j = 779 then 0x803d94bde6aafd68705092801b934352e45 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 260 oHint uHint (260+k)) 512 11 := by
  decide +kernel


theorem checked : Rows 260 261 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row260

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
