import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row055

private def oHint (j : Nat) : Nat := (if j < 507 then (if j < 468 then (if j < 387 then (if j < 385 then (if j = 384 then 0xa78d295b0603e504173e4074a8c80185f4d else 0) else (if j < 386 then (if j = 385 then 0xaccc999f210063e3e33e3df728ac067a75c else 0) else (if j = 386 then 0xad8ea91b0d0062455f2c4836789c047af43 else 0))) else (if j < 388 then (if j = 387 then 0xb28ec9aafd0820657b1048b8d8700175b3d else 0) else (if j < 467 then (if j = 388 then 0xac4bd8c33a026274c3333c7658e40176b77 else 0) else (if j = 467 then 0xb30de90326052453e74543b5d87c0176f7b else 0)))) else (if j < 473 then (if j < 469 then (if j = 468 then 0xb40ea952f61162d443304736a8500179f5f else 0) else (if j < 472 then (if j = 469 then 0xb9cef9871409a1446b3347b9283c016e767 else 0) else (if j = 472 then 0xb84c08db54049fe4db2c3cb9e8980164398 else 0))) else (if j < 474 then (if j = 473 then 0xb1cf5897050c22b4fb394a75586c017bf5a else 0) else (if j < 476 then (if j = 474 then 0xbb50e952f4121f05d7044f796824016e34c else 0) else (if j = 476 then 0xbc9158dafe1261e4933f503738000171f68 else 0))))) else (if j < 613 then (if j < 610 then (if j < 608 then (if j = 507 then 0xd29efaa15dffc4d2db03ce18bed01c19ef5 else 0) else (if j < 609 then (if j = 608 then 0x68ad9564eb93fff8356e5f25dd4e30325be else 0) else (if j = 609 then 0x68ad65b0bd943ff8b9695ca72d162c315c9 else 0))) else (if j < 611 then (if j = 610 then 0x62adf5ecfb9e7ff7c52e6023cdda4033da3 else 0) else (if j < 612 then (if j = 611 then 0x672e25a0f196bff859475f65bd86322f9b9 else 0) else (if j = 612 then 0x68edb5910a917ff7e16360e5ad8e22325bb else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x606dd64917a1fff7350f5e63ce322d361a0 else 0) else (if j < 615 then (if j = 614 then 0x622e663111a2bff794ff5d650e1629319ab else 0) else (if j = 615 then 0x5e6ec64cfeac7ff79ce459e4be2e412fda5 else 0))) else (if j < 617 then (if j = 616 then 0x64ade5f4ed9cfff8152c59667d8e2a325c1 else 0) else (if j < 618 then (if j = 617 then 0x612d664cce9bfff7d9485c252d7a3e361ac else 0) else (if j = 618 then 0x5230e6d128bb7fb53cf750e5bffe2d26d80 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 366 then (if j < 270 then (if j < 189 then (if j < 135 then (if j < 103 then (if j < 101 then (if j = 99 then 0x80001871e7abdf44c6297820fa29f3769b7 else 0) else (if j < 102 then (if j = 101 then 0x8000183a109f9d052e497861d9d9dd7a9c0 else 0) else (if j = 102 then 0x80001851c29e9b15fa7f75a0e9d1cc7d9e0 else 0))) else (if j < 104 then (if j = 103 then 0x80001935dba39c457a297b6169e9dc76dca else 0) else (if j < 134 then (if j = 104 then 0x8000190213a925648994886289a6086c596 else 0) else (if j = 134 then 0x80001a5d2c672906f2519114264231a023c else 0)))) else (if j < 166 then (if j < 136 then (if j = 135 then 0x800019c95c6064d7e26b8f155652329a242 else 0) else (if j < 137 then (if j = 136 then 0x8000194d404da7b8aa938fd4d6064d97647 else 0) else (if j = 137 then 0x80001979036a2ae7a65e8ed4e6123b9fe3b else 0))) else (if j < 172 then (if j = 166 then 0x803e9ffd6a392424964c3f1e5be1bcc5d50 else 0) else (if j < 186 then (if j = 172 then 0x80001d92061a6be3768891d68796057fa78 else 0) else (if j = 186 then 0x8000193dcd60e5672e3d865717623c80e68 else 0))))) else (if j < 246 then (if j < 192 then (if j < 190 then (if j = 189 then 0x80001a25374fa728966b9254660e3f9a644 else 0) else (if j < 191 then (if j = 190 then 0x800019b17168e5783a1a8e55c67a259da34 else 0) else (if j = 191 then 0x800019052262abf86a3a8e94f612449f633 else 0))) else (if j < 238 then (if j = 192 then 0x800019855f5faae732469054164e429e632 else 0) else (if j < 241 then (if j = 238 then 0x803ff9f3197560f12e3d77c898ca11de9d8 else 0) else (if j = 241 then 0x803ff84ada5d25d35a6b738968f62cd61da else 0)))) else (if j < 251 then (if j < 248 then (if j = 246 then 0x803fff19c3326743ee3f411c2c2dd8c294b else 0) else (if j < 250 then (if j = 248 then 0x803ffc71ed60a91505a63e5bdb91dbc7d69 else 0) else (if j = 250 then 0x803fff255c3fe8f51e073a1cac35cac2969 else 0))) else (if j < 262 then (if j = 251 then 0x803ffbe28637a953ea144e5b2b6df6be54d else 0) else (if j < 265 then (if j = 262 then 0x803fff01c6352bc411e6461c5bd9c5c4955 else 0) else (if j = 265 then 0x803ff6072c7e2aa339e17548695e17d55da else 0)))))) else (if j < 327 then (if j < 321 then (if j < 316 then (if j < 286 then (if j = 270 then 0x80001cc1d74fe485c2058325a5b99c7d69a else 0) else (if j < 289 then (if j = 286 then 0x8000180e5e6fa0b6025476256679c776a8e else 0) else (if j = 289 then 0x8000184e516c5cd71658746506c5a57d68d else 0))) else (if j < 317 then (if j = 316 then 0x80001926a7945ef9208182638a650070256 else 0) else (if j < 320 then (if j = 317 then 0x80001876ae991c4a646e7fe40a79056ce5d else 0) else (if j = 320 then 0x800018a2a68d9cf8790a82638a3d1a6ce57 else 0)))) else (if j < 324 then (if j < 322 then (if j = 321 then 0x800019ee5b941f55a97389a17a452f6b649 else 0) else (if j < 323 then (if j = 322 then 0x800019625e999c66797a87621a593367e4f else 0) else (if j = 323 then 0x80001996899adab858e087232a691468a55 else 0))) else (if j < 325 then (if j = 324 then 0x800018069097d989b90680a3ba59226965b else 0) else (if j < 326 then (if j = 325 then 0x8000197a8994d7e6e18b88a2fa3d2f66251 else 0) else (if j = 326 then 0x80001a72499c5a93da068fa06a654664a44 else 0))))) else (if j < 352 then (if j < 331 then (if j < 328 then (if j = 327 then 0x800019823da017b601e48aa16a6d446364c else 0) else (if j < 330 then (if j = 328 then 0x800019667ba09478115988632a712962a54 else 0) else (if j = 330 then 0x80001716c39c525ce8a47d24fa6d1069a62 else 0))) else (if j < 348 then (if j = 331 then 0x80001a56479f569555e490614a653e61249 else 0) else (if j < 349 then (if j = 348 then 0x80133502778d8c2ffd50619fe92d64b45ff else 0) else (if j = 349 then 0x801244e67b89ceeffd35601f991163b7e01 else 0)))) else (if j < 357 then (if j < 354 then (if j = 352 then 0x801024867986140ffd0d5e1f89095bbb603 else 0) else (if j < 355 then (if j = 354 then 0x8009445a9481d2fffd1d51df49352ccde10 else 0) else (if j = 355 then 0x800474167784933ffd3f4d9f994d12d5210 else 0))) else (if j < 358 then (if j = 357 then 0x800014a6777d913ed99f47e0593d05da617 else 0) else (if j < 359 then (if j = 358 then 0x800453fe947891effd6c4b60091d0dd8a15 else 0) else (if j = 359 then 0x8000141e697dd27e7dd1479fa954f5dde20 else 0))))))) else (if j < 668 then (if j < 451 then (if j < 418 then (if j < 415 then (if j < 368 then (if j = 366 then 0x80351582015b9f3d6dd84e56c87930ffe01 else 0) else (if j < 374 then (if j = 368 then 0x803524bded5e605d5a084fd6787540ffdf3 else 0) else (if j = 374 then 0x80001462807593eddddb49209924ffd8e21 else 0))) else (if j < 416 then (if j = 415 then 0x8000165133a22259ba254696ba3e4296247 else 0) else (if j < 417 then (if j = 416 then 0x800019a650989764da378ca09a395864e49 else 0) else (if j = 417 then 0x8000192a739d92f675fd89626a4d466224f else 0)))) else (if j < 441 then (if j < 419 then (if j = 418 then 0x80001852929353d9357f876489e53064e58 else 0) else (if j < 440 then (if j = 419 then 0x800018ca509dd477f1c088a29a394263652 else 0) else (if j = 440 then 0x803ff778dbcaddf999d456a829a6a73124d else 0))) else (if j < 442 then (if j = 441 then 0x800014ba607b8f4ea1e845df6934fde1220 else 0) else (if j < 450 then (if j = 442 then 0x8000147a607e0e5eb9f7465fc91d02e021b else 0) else (if j = 450 then 0x8000159260730f5d5624479ff8f912db224 else 0))))) else (if j < 662 then (if j < 567 then (if j < 454 then (if j = 451 then 0x80001592387e125bf24b4da059091dcf226 else 0) else (if j < 455 then (if j = 454 then 0x8000161a6174d17b42604ce118e126cd227 else 0) else (if j = 455 then 0x8000163a4575903b72784ca058d12bcea2e else 0))) else (if j < 660 then (if j = 567 then 0x80358ffdd67f12d6097edc1c073a135219d else 0) else (if j < 661 then (if j = 660 then 0x80001882158ea6a5b5b97ba1ca2a297456e else 0) else (if j = 661 then 0x80001859cf9a65e5260c80211a66316f167 else 0)))) else (if j < 665 then (if j < 663 then (if j = 662 then 0x80001975bda460a581ea7fe0aa821d6f576 else 0) else (if j < 664 then (if j = 663 then 0x800018a9b79ea065c62e8160ba6a1d6e57d else 0) else (if j = 664 then 0x80001929df9aa3b565d97f611a56287096e else 0))) else (if j < 666 then (if j = 665 then 0x8000197607a5a2e54d8278e14a92207456c else 0) else (if j < 667 then (if j = 666 then 0x8000191a0ea1a0358dbe79e19a6e1576171 else 0) else (if j = 667 then 0x80001942349d6434e9897a61fa462177561 else 0)))))) else (if j < 682 then (if j < 676 then (if j < 673 then (if j < 669 then (if j = 668 then 0x800018662a9c25b5759578221a622375d68 else 0) else (if j < 672 then (if j = 669 then 0x80001891c3a76344862880e0daa2256f963 else 0) else (if j = 672 then 0x80397087ff3319497f1562aa98291355b5e else 0))) else (if j < 674 then (if j = 673 then 0x803961f3ff28dc888af35ea9b834f85cf74 else 0) else (if j < 675 then (if j = 674 then 0x803a5007d050d9690f0960a9a824ff5bb6c else 0) else (if j = 675 then 0x80398007c3519a69030760aa6818fa5a36d else 0)))) else (if j < 679 then (if j < 677 then (if j = 676 then 0x80388007965ed7798b0a63a8a8012b5ab52 else 0) else (if j < 678 then (if j = 677 then 0x803ee007e843977917435769681ce557bc0 else 0) else (if j = 678 then 0x803e1273ff199c880f305369b838c65c3d2 else 0))) else (if j < 680 then (if j = 679 then 0x803db007e140d8f9173f57ea3814e055bbe else 0) else (if j < 681 then (if j = 680 then 0x803ff23b3951578807774fe79810dd5d3ea else 0) else (if j = 681 then 0x803eb007676c58a81b4f54a8d800cd5efcf else 0))))) else (if j < 710 then (if j < 685 then (if j < 683 then (if j = 682 then 0x80383007317c9918f30561a827f5176075a else 0) else (if j < 684 then (if j = 683 then 0x803b9007288356a89f315c2767f90461788 else 0) else (if j = 684 then 0x803fa54eb7395bd713924ae75834c062bff else 0))) else (if j < 686 then (if j = 685 then 0x803e00070c7d96b8bb5c566807e8f15bbc1 else 0) else (if j < 687 then (if j = 686 then 0x803dc00679a91857ab6c54e777dcd0673bf else 0) else (if j = 687 then 0x803a4006ad9fd798972e5de6e7d90f64b75 else 0)))) else (if j < 716 then (if j < 713 then (if j = 710 then 0x803ffabdd2689b54a304c3db489d05875f1 else 0) else (if j < 715 then (if j = 713 then 0x803ff4e5fb8498a5bbc34a25a7f8c56b3ff else 0) else (if j = 715 then 0x803ff28600a7d4d713ad4ea567d8e6673e6 else 0))) else (if j < 719 then (if j < 718 then (if j = 716 then 0x803ff276418ed5c7bf994c6727f0d460bf8 else 0) else (if j = 718 then 0x803f96acf7a19855a7ef48e437ecd16efff else 0)) else (if j < 762 then (if j = 719 then 0x803ff58d37b057056fdc4f247794ce733e9 else 0) else (if j = 762 then 0x803ff496668ce2961e9260a587eb5f1726e else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 55 oHint uHint (55+k)) 720 8 := by
  decide +kernel


theorem checked : Rows 55 56 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row055

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
