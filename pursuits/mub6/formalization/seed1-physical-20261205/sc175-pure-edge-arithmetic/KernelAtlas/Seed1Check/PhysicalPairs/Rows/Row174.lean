import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row174

private def oHint (j : Nat) : Nat := (if j < 674 then (if j < 436 then (if j < 428 then (if j < 425 then (if j < 424 then (if j = 423 then 0xc70eb947ff5def221cba85e4c72b87271a7 else 0) else (if j = 424 then 0xc60f78b7ff5cef31e4ef80e677079828594 else 0)) else (if j < 426 then (if j = 425 then 0xc791292bff582dd2c8c27da267e78f259bd else 0) else (if j < 427 then (if j = 426 then 0xc99188fbff522fd2c4c87ae8e6ef8c2719c else 0) else (if j = 427 then 0xcb51c927ff5670e224c279e5b71b9d2cda1 else 0)))) else (if j < 431 then (if j < 429 then (if j = 428 then 0xccd008fbff5bb1a13ce680a856af9b2cd78 else 0) else (if j < 430 then (if j = 429 then 0xc792e8abff506e7314e47627b75f8e26da5 else 0) else (if j = 430 then 0xc99308e7ff536f828cdb7624d77fa12b9a7 else 0))) else (if j < 433 then (if j = 431 then 0xca12a897ff53714208f575e9569fa72f582 else 0) else (if j < 434 then (if j = 433 then 0xcd94d8bfff463092c8fd71a9b763922a586 else 0) else (if j = 434 then 0xd055f913ff437142c0ea6be677df9d2d59a else 0))))) else (if j < 456 then (if j < 445 then (if j < 443 then (if j = 436 then 0xd0d2f8dfff51333190ec72ea86a7aa2f976 else 0) else (if j < 444 then (if j = 443 then 0xcc58cffe015fea35d45c79d74957a37b0c7 else 0) else (if j = 444 then 0xc9584ffe1962e9f5784f7dd828f786794e5 else 0))) else (if j < 446 then (if j = 445 then 0xcad8bffe115fe85558877ed7e93b827d8c7 else 0) else (if j < 447 then (if j = 446 then 0xc9985ffe025d29b58c7d8c17a8bb87738da else 0) else (if j = 447 then 0xcc99effe165c6a15f04f7857c9778f798d7 else 0)))) else (if j < 506 then (if j < 503 then (if j = 456 then 0xcb9a1ffe1e58a865808a8557d92f7477cd6 else 0) else (if j < 504 then (if j = 503 then 0xcad91ffddf5a69e6048f86d6c92799768c3 else 0) else (if j = 504 then 0xcb9a1ffdfb5729a604818617493f8b744cf else 0))) else (if j < 672 then (if j = 506 then 0xcddb5ffdf457a9c59c9f7cd5d99b9b7dcbd else 0) else (if j < 673 then (if j = 672 then 0x5531cffcf64d9a0b197adf16c339beca55e else 0) else (if j = 673 then 0x4ff14fe0c35a18fb5586ffd711d1adba17f else 0)))))) else (if j < 685 then (if j < 679 then (if j < 676 then (if j < 675 then (if j = 674 then 0x4d324ffd0b52182b396af3163215c2c5170 else 0) else (if j = 675 then 0x4e308ffcd7561a2b1977e7982279a4c657e else 0)) else (if j < 677 then (if j = 676 then 0x52f0fffd12455a6b057eda1912e5d2c9951 else 0) else (if j < 678 then (if j = 677 then 0x5170bffcfa49599b258df5d8e1edd2b9562 else 0) else (if j = 678 then 0x54ee9ffc9a589bcacda3f7db81c9beacd7e else 0)))) else (if j < 682 then (if j < 680 then (if j = 679 then 0x53aefffcc64d9beae998e71af271bbba170 else 0) else (if j < 681 then (if j = 680 then 0x55ee1ffce5445bfab5abef1c7201d9ac56b else 0) else (if j = 681 then 0x4b6f7ffcdd511a0b1987fd1a9139bab4d7f else 0))) else (if j < 683 then (if j = 682 then 0x4befbffcf84c9a9b0178e21a7231b7c5d70 else 0) else (if j < 684 then (if j = 683 then 0x4970dffd1a46990b5174f4d9e155d2c0161 else 0) else (if j = 684 then 0x5d2baffcb4499f2a21badedef2a9d8a397d else 0))))) else (if j < 716 then (if j < 713 then (if j < 686 then (if j = 685 then 0x50ae6ffced421bfb0198e4dc821dc9ba564 else 0) else (if j < 687 then (if j = 686 then 0x44ee7ffce94ddacb3974f6dcd0d9b1b9d83 else 0) else (if j = 687 then 0x472fcffd14439a6b516fe45c8175c9c7d5b else 0))) else (if j < 714 then (if j = 713 then 0x532c6ffcde479cfa6da7f3de6181d2a3584 else 0) else (if j < 715 then (if j = 714 then 0x5f6a0ffcc8426159c1b8da6022c9e19c189 else 0) else (if j = 715 then 0x4cee1ffd04391b8b4998f25e7119ddb295c else 0)))) else (if j < 723 then (if j < 717 then (if j = 716 then 0x502c8ffcdc419d4ad5a2ea1e01bdc9b0d75 else 0) else (if j < 718 then (if j = 717 then 0x4a2c7ffcdc461d3b0586f39f70f5bcad984 else 0) else (if j = 718 then 0x54eb6ffcf7349ebaadade4e011f1d9a5d77 else 0))) else (if j < 764 then (if j = 723 then 0x506afffce839dffad18aeca18145cea3182 else 0) else (if j < 765 then (if j = 764 then 0x63afcc8ea50066a29b1aa724742a5d1e32c else 0) else (if j = 765 then 0x65b34d8244006b610f51be64331e8f01352 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 538 then (if j < 306 then (if j < 209 then (if j < 204 then (if j < 200 then (if j < 199 then (if j = 197 then 0x800019519a69aa060a40ed9961be7d4d68a else 0) else (if j = 199 then 0x80001911af5da837024de79a12067c4c68a else 0)) else (if j < 201 then (if j = 200 then 0x800019d1655bead64275f35931328f4b28f else 0) else (if j = 201 then 0x800019d5c14f6686e66aead8d222784b693 else 0))) else (if j < 207 then (if j < 205 then (if j = 204 then 0x800019f96b4ce6979a94eb9a6182844d28a else 0) else (if j = 205 then 0x80001a5d8f5da516ee54efd8d1d6734f685 else 0)) else (if j < 208 then (if j = 207 then 0x80001afdfb4ea3062a54c62b41ee403b688 else 0) else (if j = 208 then 0x80001b91f04aa4959a53ceab1186433768f else 0)))) else (if j < 222 then (if j < 211 then (if j < 210 then (if j = 209 then 0x80001b6e135d9f35ee2eca2d119a2f3c27e else 0) else (if j = 210 then 0x80001c1a0a5aa0c54a26d26d01323238285 else 0)) else (if j < 212 then (if j = 211 then 0x80001c11cd52a3562a28cfabe1724238283 else 0) else (if j = 212 then 0x80001c75e650e375a619d6abd13a3f34a86 else 0))) else (if j < 226 then (if j < 223 then (if j = 222 then 0x8000179a7c342bca8971c0e6e2226e8298f else 0) else (if j = 223 then 0x8000185a633168aaad90bda562b65e86d8c else 0)) else (if j < 265 then (if j = 226 then 0x800017fab03de7e9dd67c26642765384d8f else 0) else (if j = 265 then 0x8000145f1a726af8d91f79eb4881b48ed5b else 0))))) else (if j < 491 then (if j < 360 then (if j < 322 then (if j < 321 then (if j = 306 then 0x8000186d678752783b2e59570c8e285ce6c else 0) else (if j = 321 then 0x8000175a00867153e9fa5b6289e21c821d3 else 0)) else (if j < 326 then (if j = 322 then 0x800016ce0090ac73965a55235a360384dda else 0) else (if j = 326 then 0x8000173a049127f2b2bb4fa33a5a0483deb else 0))) else (if j < 416 then (if j < 378 then (if j = 360 then 0x8000163db19260a8fe2d94de637a877b271 else 0) else (if j = 378 then 0x800015392898e7f8aa7f93dc43628981683 else 0)) else (if j < 476 then (if j = 416 then 0x8000167e0a942073473047644aa9ee881ed else 0) else (if j = 476 then 0x803b850df7791256e7ff9dd4a5b58c5b7d9 else 0)))) else (if j < 529 then (if j < 510 then (if j < 494 then (if j = 491 then 0x800016323ac71826f1e791d58c197858a7d else 0) else (if j = 494 then 0x800015fa0ecc1587162d92158bfd7456a8d else 0)) else (if j < 527 then (if j = 510 then 0x803ff651446594ebd75919e37a85c47173f else 0) else (if j = 527 then 0x8000136f54946478e50963f885d27d5f577 else 0))) else (if j < 532 then (if j < 530 then (if j = 529 then 0x8000134f729c26a840d960bb659e8d5956c else 0) else (if j = 530 then 0x800012cf369aa6183d42653855ea805e171 else 0)) else (if j < 533 then (if j = 532 then 0x800014936b89e328390cdb1367a27d4adc3 else 0) else (if j < 537 then (if j = 533 then 0x800013b7988021193d1ed31487de7c4edb1 else 0) else (if j = 537 then 0x80001e70f8861df51e2df90ce7c25938224 else 0))))))) else (if j < 561 then (if j < 547 then (if j < 542 then (if j < 540 then (if j < 539 then (if j = 538 then 0x80001d18fb7d22957e43e5cec7d2633ce31 else 0) else (if j = 539 then 0x80001d80ec8a21d56616ebcef7da6339e20 else 0)) else (if j < 541 then (if j = 540 then 0x80001d3d2e8be0a4ea0eea8ea7de5d3e21e else 0) else (if j = 541 then 0x80001c60cc8264563641da907802663d234 else 0))) else (if j < 544 then (if j < 543 then (if j = 542 then 0x80001bc1158825559e1ed61068126c41e29 else 0) else (if j = 543 then 0x8000155afb7c2448c14ecb1417fa76549c2 else 0)) else (if j < 546 then (if j = 544 then 0x800014f71a836568c517c713f86a7955db2 else 0) else (if j = 546 then 0x800015cf8388e15864bddf5267ae7b475ce else 0)))) else (if j < 554 then (if j < 550 then (if j < 549 then (if j = 547 then 0x8000160b2a8ee1176d2fe192477e6f48ddb else 0) else (if j = 549 then 0x8000151b089823474d4ed95377b26a4c1d4 else 0)) else (if j < 551 then (if j = 550 then 0x800015232c8adfb84158d713e7b6694e9cc else 0) else (if j = 551 then 0x800016f7508c1b37d51ee6d1c77669465e1 else 0))) else (if j < 556 then (if j < 555 then (if j = 554 then 0x80001cad1e84a185be1ce60e97f25d3f22a else 0) else (if j = 555 then 0x80001c51488f213599eee38f28065a41a1d else 0)) else (if j < 558 then (if j = 556 then 0x80001b84fe7f26164e30d25068226d41634 else 0) else (if j = 558 then 0x80001b21498ee415cdfed191182e6146622 else 0))))) else (if j < 753 then (if j < 741 then (if j < 670 then (if j < 566 then (if j = 561 then 0x80001c14fa88a3066614dbd0281a5e3f62b else 0) else (if j = 566 then 0x80001a796377e4875a048d2b6642b03c9e1 else 0)) else (if j < 671 then (if j = 670 then 0x80388bea777d1f42c1f2ffca5859df4d22f else 0) else (if j = 671 then 0x803cbb4a945deb12d1bcffc619d5ca47a3d else 0))) else (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff7c54fb87e42755d150f6e7764785d4 else 0) else (if j = 742 then 0x803ff7f918a53d4315bb1d50ddbf81711c9 else 0)) else (if j < 744 then (if j = 743 then 0x803ff8555dbbbe6360e30a0f8f0b61781dd else 0) else (if j = 744 then 0x803ff8ad2cabbdf0f1df130f6e936b795c8 else 0)))) else (if j < 759 then (if j < 756 then (if j < 754 then (if j = 753 then 0x803ff6c5c4b57dd60c5819910df36b719e1 else 0) else (if j = 754 then 0x803ff4e604b27cb6589c214fedd379705d5 else 0)) else (if j < 758 then (if j = 756 then 0x803ff561e8a2bcf5a50125d02d7f916d5c6 else 0) else (if j = 758 then 0x803ff7ad43b17cd249ac124e3ee773779ca else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x803ff70da9aefcf3792c0bce5f3b757a9c2 else 0) else (if j = 760 then 0x803ff5cdf2a03cc7d05e28128ceb8a689d7 else 0)) else (if j < 767 then (if j = 761 then 0x803fb62620b2fd26f40119901e3b67715e5 else 0) else (if j < 780 then (if j = 767 then 0x8039e5917b8afff65960845d055bbd531bd else 0) else (if j = 780 then 0x803905b5508ffff521bc7fdff503ad569b6 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 174 oHint uHint (174+k)) 608 1 := by
  decide +kernel


theorem checked : Rows 174 175 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row174

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
