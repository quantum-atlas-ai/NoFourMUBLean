import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row028

private def oHint (j : Nat) : Nat := (if j < 619 then (if j < 500 then (if j < 462 then (if j < 460 then (if j < 459 then (if j = 458 then 0xba65fbddab03674b2e22a1b086fc0192e68 else 0) else (if j = 459 then 0xbc64dbe1c109a59b260fa3f0a70c0193656 else 0)) else (if j < 461 then (if j = 460 then 0xb726eb01dc04e70a0e6d9ab127240190e79 else 0) else (if j = 461 then 0xb867fbe9b70e665a123d9cb206c8018fa7f else 0))) else (if j < 464 then (if j < 463 then (if j = 462 then 0xb9e53b19bb00680b3a3fa42f07600295253 else 0) else (if j = 463 then 0xbb664b95b90d268ab22ba3f047240192a59 else 0)) else (if j < 465 then (if j = 464 then 0xb6661b0dca0067da82629c7007380593e6f else 0) else (if j = 465 then 0xb5a76ad5bf03a8fa2a749cefb7480193674 else 0)))) else (if j < 576 then (if j < 509 then (if j < 508 then (if j = 500 then 0xc666ddf85fffcd14be35ced55e0c9e21ec6 else 0) else (if j = 508 then 0xbaa62ba9d001a6eac2349fb10714018ee72 else 0)) else (if j < 575 then (if j = 509 then 0xb3266addce0068ca4a6999af174c208fe7a else 0) else (if j = 575 then 0x2391e5f48affd97842533d808b7d83fe6b9 else 0))) else (if j < 578 then (if j < 577 then (if j = 576 then 0x29918510d5fa5b795df145c04b8596ffe7e else 0) else (if j = 577 then 0x359146509cef5b692e1443852b555effe7c else 0)) else (if j < 581 then (if j = 578 then 0x31cfb6a494fa5a7796513ec23c1956ffe98 else 0) else (if j < 582 then (if j = 581 then 0x33cff5accbf11c596de743431bc17fffe62 else 0) else (if j = 582 then 0x3acf272473edd9386e613c860bfd45ffe7c else 0)))))) else (if j < 628 then (if j < 623 then (if j < 621 then (if j < 620 then (if j = 619 then 0xb1e731d5c5a42d18822a717308f25e00670 else 0) else (if j = 620 then 0xb46751c5afa76f685a1a70f2596a600065c else 0)) else (if j < 622 then (if j = 621 then 0xb268e239b1ad6d081a186d3478be5c00678 else 0) else (if j = 622 then 0xade8d1a9baa0ec989651723348626800683 else 0))) else (if j < 625 then (if j < 624 then (if j = 623 then 0xade85179c99deb98de587372d8825d00689 else 0) else (if j = 624 then 0xb027a1b9ae9c6e68c24472b1e9126d00668 else 0)) else (if j < 626 then (if j = 625 then 0xaca88155a79a6d592665743198b26d0067e else 0) else (if j < 627 then (if j = 626 then 0xafa9c21593a92cc88a386f3338be670067b else 0) else (if j = 627 then 0xaf2962299aa5ad78623d6f7328b6730066f else 0))))) else (if j < 647 then (if j < 632 then (if j < 629 then (if j = 628 then 0xa92a3205a59f2a18f26771b32806690069e else 0) else (if j = 629 then 0xaba901bda29bacf8de65733208827a0067a else 0)) else (if j < 646 then (if j = 632 then 0xb3a7c1b5d9a1a8c85e786e3139ea5d0065b else 0) else (if j = 646 then 0x274eb5e854fb1ac8ce663a823b9978ffea8 else 0))) else (if j < 650 then (if j < 649 then (if j = 647 then 0x3890d548d9ed5d1a35c24b04ab416fffe57 else 0) else (if j = 649 then 0x44cf551910e71e3aed724d857bd55dffe2b else 0)) else (if j < 651 then (if j = 650 then 0x3a8e16447aeedbc966274105cbb152ffe70 else 0) else (if j < 654 then (if j = 651 then 0x364c56886efa5957ea7a3b42ac894affe90 else 0) else (if j = 654 then 0x3a8c4578c7f59c2959ef43022c7167ffe5d else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 319 then (if j < 134 then (if j < 113 then (if j < 69 then (if j < 66 then (if j < 65 then (if j = 57 then 0x8000132f6ae6d451c25977e70986915256b else 0) else (if j = 65 then 0x8000194284565ad742567ce48759db77238 else 0)) else (if j < 67 then (if j = 66 then 0x800016e280779518aa6e7424c789cc79650 else 0) else (if j < 68 then (if j = 67 then 0x80001a766655de5751ee80a4c74def73e21 else 0) else (if j = 68 then 0x80001812787618274a577924e77de273e3e else 0)))) else (if j < 72 then (if j < 70 then (if j = 69 then 0x800015a6ad91cde91a7d6d65f7c9b77b655 else 0) else (if j < 71 then (if j = 70 then 0x800015d2559a94591242712517add775e53 else 0) else (if j = 71 then 0x800013c6b59bced9b292682607f99b7d670 else 0))) else (if j < 77 then (if j = 72 then 0x80001b3a673e20e702068224775dd678624 else 0) else (if j < 112 then (if j = 77 then 0x80001776c66495e8166875e60791bb7a243 else 0) else (if j = 112 then 0x800018b5cfab61249e22a020986a8155982 else 0))))) else (if j < 123 then (if j < 117 then (if j < 114 then (if j = 113 then 0x800017a5b396de066a9099a0783246645a9 else 0) else (if j < 115 then (if j = 114 then 0x80001811e7a0a4850e0b9ce0989e6d5c57c else 0) else (if j = 115 then 0x800019add4b79d648df2a4a128429949d89 else 0))) else (if j < 118 then (if j = 117 then 0x80001865dbaa5a15be579ea1480e75541a4 else 0) else (if j < 122 then (if j = 118 then 0x800018a5e09d9c65825d9fe147f2675ad9b else 0) else (if j = 122 then 0x80001861a2882166be609aa0585e32689a1 else 0)))) else (if j < 127 then (if j < 124 then (if j = 123 then 0x80001919849c1d6686529ea0583a4f5c5ad else 0) else (if j < 126 then (if j = 124 then 0x80001849f09cdf9632099c61486a5f5a196 else 0) else (if j = 126 then 0x80001939d699a4154de6a0a0c88a615b580 else 0))) else (if j < 131 then (if j = 127 then 0x80001866169921a54e029de1a852655c184 else 0) else (if j < 132 then (if j = 131 then 0x803ffd9e60415ef551ee675e588a76ae530 else 0) else (if j = 132 then 0x803ffc1e5d4a62c645b4691c58be80a9547 else 0)))))) else (if j < 197 then (if j < 172 then (if j < 142 then (if j < 135 then (if j = 134 then 0x80001a65dc901686f622aa6237664262190 else 0) else (if j < 138 then (if j = 135 then 0x80001a29e48a54f78235a8e247565961185 else 0) else (if j = 138 then 0x800019f1e6959776f20ea6e29792475f195 else 0))) else (if j < 143 then (if j = 142 then 0x800019cd4769ab467a3fadd4e3f6da83614 else 0) else (if j < 151 then (if j = 143 then 0x800019c93b5e2a272a64ae9543c2ec7d61e else 0) else (if j = 151 then 0x80001a90fc61a9a72e6bb094f392db81627 else 0)))) else (if j < 186 then (if j < 181 then (if j = 172 then 0x8039bffe571aa942660c5a9e8a85c4ba168 else 0) else (if j < 184 then (if j = 181 then 0x803ffd4a662ae7c5f1a3689ac9567aa5554 else 0) else (if j = 184 then 0x803ffd261f5aa6161148655cc89675ab55d else 0))) else (if j < 190 then (if j = 186 then 0x803ffbae8a5226f50993685c68c65ab6d39 else 0) else (if j < 196 then (if j = 190 then 0x80001a75fa8fd367fdefab2207964066576 else 0) else (if j = 196 then 0x80001939796ee9475606aa15d45ac386a07 else 0))))) else (if j < 229 then (if j < 201 then (if j < 199 then (if j = 197 then 0x800018796f736f56b9f1a9d55432df88df7 else 0) else (if j < 200 then (if j = 199 then 0x8000186981676cc7d5f7aa55b426e784dfb else 0) else (if j = 200 then 0x800019592c662e87122badd513a6f782e0b else 0))) else (if j < 204 then (if j = 201 then 0x8000198d7f592927da27ad951422df80a0f else 0) else (if j < 205 then (if j = 204 then 0x800019f5245328685e6daf15c39ee97b627 else 0) else (if j = 205 then 0x80001a255560e7c79632ae15240ecb8321a else 0)))) else (if j < 259 then (if j < 231 then (if j = 229 then 0x80320671fa4733485205921a4423ff42a01 else 0) else (if j < 232 then (if j = 231 then 0x803285ce0b423528d9f1941a2433ff3ee03 else 0) else (if j = 232 then 0x80328626044cb4386de192dae40bff3e20b else 0))) else (if j < 265 then (if j = 259 then 0x80001d34ff5ce3759a96aa16456e8c64e78 else 0) else (if j < 315 then (if j = 265 then 0x803443421162f807e21b905ad417ff3e612 else 0) else (if j = 315 then 0x800db442aa81ce3ffd6466de887d72b760d else 0))))))) else (if j < 454 then (if j < 384 then (if j < 357 then (if j < 354 then (if j < 330 then (if j = 319 then 0x8001e422bd7607fffde95d5eb8294dcba1a else 0) else (if j < 353 then (if j = 330 then 0x800773968384895ffdf25f1e68694ac9e16 else 0) else (if j = 353 then 0x800a66f6b48f208d100194216849c360e35 else 0))) else (if j < 355 then (if j = 354 then 0x800a36eeba8e1fad4c0194615835ca5fa37 else 0) else (if j < 356 then (if j = 355 then 0x8002b7dea79760dbcc019e20e889cd4fa40 else 0) else (if j = 356 then 0x80001892af9621aa9c10a2a0c899bb4ee42 else 0)))) else (if j < 373 then (if j < 358 then (if j = 357 then 0x800019328e99dc1874e0a5a068b5d647e3b else 0) else (if j < 372 then (if j = 358 then 0x8000179acb8d9f1b78459e61e87dbc4e249 else 0) else (if j = 372 then 0x800019926d92e1b6ed0ca59f68b1cf4f237 else 0))) else (if j < 374 then (if j = 373 then 0x800019f64e9a5b85cda2a85ea8e1e149e33 else 0) else (if j < 375 then (if j = 374 then 0x8000189a918d5fe83507a220388dd34ea3d else 0) else (if j = 375 then 0x80001a2e7194dc95758baa5f18b1de4a231 else 0))))) else (if j < 442 then (if j < 417 then (if j < 385 then (if j = 384 then 0x80001af25a5c20e6d59eb767c50a485e1a1 else 0) else (if j < 386 then (if j = 385 then 0x80001b76905c9ce6759bbda864b6445d599 else 0) else (if j = 386 then 0x80001ab67c5e9cd78598b8a874c2515b1a5 else 0))) else (if j < 422 then (if j = 417 then 0x800014867d7acaad0a8d625f07bd67c4a22 else 0) else (if j < 441 then (if j = 422 then 0x803a54a9075d25be2a7c661346d1bdffdcf else 0) else (if j = 441 then 0x800019365e941c782534a4dfc89ddb4ba3c else 0)))) else (if j < 451 then (if j < 449 then (if j = 442 then 0x8000196e649dd44715c3a69f78d5e747236 else 0) else (if j < 450 then (if j = 449 then 0x80001b124799d5e26698b0dc18f9fe47628 else 0) else (if j = 450 then 0x80001a025995171605e1aa1ed8a9ec48634 else 0))) else (if j < 452 then (if j = 451 then 0x80001a363a9b15949e4eaadd48f1f44962f else 0) else (if j < 453 then (if j = 452 then 0x80001a823c91ddb4ddcbaade08c1e34c630 else 0) else (if j = 453 then 0x80001a664893dd23a614a91d48ddec4e22d else 0)))))) else (if j < 637 then (if j < 514 then (if j < 469 then (if j < 455 then (if j = 454 then 0x80001aa66a9953536e79ae1da8c9fc46a2b else 0) else (if j < 466 then (if j = 455 then 0x80001aae549ace5352deb09be8da0d4662b else 0) else (if j = 466 then 0x80001ada88661cc5f9c8b7a854d24b5d5a4 else 0))) else (if j < 470 then (if j = 469 then 0x80001aea976e9716f5afbb6814a64a5c9a5 else 0) else (if j < 471 then (if j = 470 then 0x80001a829164584725dab828549e525c1ab else 0) else (if j = 471 then 0x80001a92a670d7071da5b8a8e47e5659dac else 0)))) else (if j < 592 then (if j < 519 then (if j = 514 then 0x800017924a5cedf49e519c23532fab26a4c else 0) else (if j < 574 then (if j = 519 then 0x80001822365a2de472589c22f35b9d2924d else 0) else (if j = 574 then 0x803ff7fb9d748b86e21fb4cac4fbc64c64a else 0))) else (if j < 598 then (if j = 592 then 0x8000161a6860f8a62d749762d2c7cd27654 else 0) else (if j < 636 then (if j = 598 then 0x80001736354f7255164f9b22b2f3d021658 else 0) else (if j = 636 then 0x800018c22e9a26b4b1a19261c8deae5bd48 else 0))))) else (if j < 670 then (if j < 643 then (if j < 638 then (if j = 637 then 0x8000194214a363b4c9a193a1490eac58d4a else 0) else (if j < 642 then (if j = 638 then 0x800018de6c8f284559468ca2c8a6a16055a else 0) else (if j = 642 then 0x80001905e69d230511ed976128d2ac57d4f else 0))) else (if j < 644 then (if j = 643 then 0x80001919c7a161858df09720b8faa85515a else 0) else (if j < 645 then (if j = 644 then 0x8000197dc5a61fa4fa0a9aa098eea855550 else 0) else (if j = 645 then 0x800019563295e4f4f59691a218ce9c5e950 else 0)))) else (if j < 707 then (if j < 671 then (if j = 670 then 0x803ffd86167d9f934dc7d41a96d9c86a9e2 else 0) else (if j < 697 then (if j = 671 then 0x803ffc12225cabe3e9afc9da7799757a5f3 else 0) else (if j = 697 then 0x803a40c3ff2f1988e73d80e8d6518b39b72 else 0))) else (if j < 708 then (if j = 707 then 0x800018661fa3a53461cc9261891aab5b140 else 0) else (if j < 709 then (if j = 708 then 0x80001911dfa91e852a0694a0b9369359956 else 0) else (if j = 709 then 0x8000182dd8a2a2a52e189520f906a857d51 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 28 oHint uHint (28+k)) 752 3 := by
  decide +kernel


theorem checked : Rows 28 29 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row028

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
