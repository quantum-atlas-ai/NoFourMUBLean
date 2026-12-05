import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row147

private def oHint (j : Nat) : Nat := (if j < 450 then (if j < 358 then (if j < 193 then (if j < 191 then (if j < 190 then (if j = 189 then 0xa2edba75a321526ffe24d7ddc7ad49a7108 else 0) else (if j = 190 then 0xa4ef4b05a0300dfffe0fde5d876d45b04e0 else 0)) else (if j < 192 then (if j = 191 then 0x9eaf5a056d29941ffe3ad59f77693baf4f5 else 0) else (if j = 192 then 0xa2ae3a759c29919ffe17da1ee79d42aa8e9 else 0))) else (if j < 356 then (if j < 194 then (if j = 193 then 0xa2f05a5d753290affe30dc5f977d3cb38bf else 0) else (if j = 194 then 0x9e6ffb05a62250cffe14dbde275d2eb30f0 else 0)) else (if j < 357 then (if j = 356 then 0x3a5907d36b2fea0964e23e2b238648ffd23 else 0) else (if j = 357 then 0x35d5572f7f3463c8a5783baa529a5dffd5b else 0)))) else (if j < 375 then (if j < 373 then (if j < 372 then (if j = 358 then 0x399736bb862de8fb1cb73eac836e3effd1d else 0) else (if j = 372 then 0x3b57986b612868e729853e6a13465bffd2b else 0)) else (if j < 374 then (if j = 373 then 0x3a1547a77430e26785d13e68329e6cffd5f else 0) else (if j = 374 then 0x391427638823e9a85d5939aab2fe6fffd34 else 0))) else (if j < 442 then (if j < 441 then (if j = 375 then 0x379307cf891fea97597e316992ae8fffd58 else 0) else (if j = 441 then 0x3b9607b7512b61b8cdc13fa7b34653ffd55 else 0)) else (if j < 449 then (if j = 442 then 0x375356f37a379a683e304128423a5bffd7c else 0) else (if j = 449 then 0x3c0fd77fac1fe6e715b63065f20ec1ffd8b else 0))))) else (if j < 743 then (if j < 454 then (if j < 452 then (if j < 451 then (if j = 450 then 0x3991f78f761fe44801db35a742b682ffd76 else 0) else (if j = 451 then 0x3c5227478d2be077a9f83ce6624687ffd7d else 0)) else (if j < 453 then (if j = 452 then 0x3c94883f681d285789a63667731a86ffd55 else 0) else (if j = 453 then 0x3c92b7f79322a71685cb38e8428297ffd51 else 0))) else (if j < 741 then (if j < 455 then (if j = 454 then 0x380dd733bb1c2726d5d72ce7d1cec0ffd8c else 0) else (if j = 455 then 0x3dccb6fbbc1b24679de130a4b1cec8ffda7 else 0)) else (if j < 742 then (if j = 741 then 0xf36313adccfcfe35482b79c01f57c4355c4 else 0) else (if j = 742 then 0xf0635451a1fabbd5a8447fc01e83c932de5 else 0)))) else (if j < 755 then (if j < 752 then (if j < 744 then (if j = 743 then 0xeae55459f3ebfda5d40174817f1b9f395e4 else 0) else (if j = 744 then 0xf1e4b485a3fffc44a45778818eefce3fd96 else 0)) else (if j < 754 then (if j = 752 then 0xe6a263c5faebbab7080583801e1b943561c else 0) else (if j = 754 then 0xdaa1d37639dd776820018bc06d674b3fe41 else 0))) else (if j < 758 then (if j < 757 then (if j = 755 then 0xe1a3941dffdf7997381f87801de76f33a45 else 0) else (if j = 757 then 0xe6a4837222e7fbb6701681001ee7713860a else 0)) else (if j < 759 then (if j = 758 then 0xf0e483c1bff7fc04e88281c01f4ba2349cc else 0) else (if j < 762 then (if j = 759 then 0xe765f3f5fcea7a16203f84401e878438dff else 0) else (if j = 762 then 0xcce2148e53c2333958018e02bc671048268 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 438 then (if j < 306 then (if j < 283 then (if j < 251 then (if j < 164 then (if j < 156 then (if j = 155 then 0x80001ad56eaa5b76d5d2a8d70a19b8785de else 0) else (if j = 156 then 0x80001ba147a058a5b267a89779f5b37bdd9 else 0)) else (if j < 241 then (if j = 164 then 0x80001b595da7db460207ab57ba11af799d2 else 0) else (if j = 241 then 0x803ff59db2ce2482c2b67cddf28de3d0664 else 0))) else (if j < 279 then (if j < 277 then (if j = 251 then 0x803f8193ffb19ba5e9a6918bdce98c55ae6 else 0) else (if j = 277 then 0x800019267e9a8bf881ea8ae34916576c956 else 0)) else (if j < 280 then (if j = 279 then 0x8000195a5a9b9c8595b28e2388aa4a6a573 else 0) else (if j < 282 then (if j = 280 then 0x800018aa6ca152981db089a2f9265769567 else 0) else (if j = 282 then 0x800019f24e955e7451e391a3c846406d575 else 0))))) else (if j < 293 then (if j < 285 then (if j < 284 then (if j = 283 then 0x80001a067a8fdbd54db39124a8864569567 else 0) else (if j = 284 then 0x800019ba5a9965448d5d9223c8464367588 else 0)) else (if j < 291 then (if j = 285 then 0x80001a96649ae9c2ad489924d7d63765988 else 0) else (if j = 291 then 0x80001a325792a025098d9423c86a4068976 else 0))) else (if j < 301 then (if j < 300 then (if j = 293 then 0x80001759658f5f0647068213b94666486f0 else 0) else (if j = 300 then 0x800016815f97164747707fd2495a6d44b14 else 0)) else (if j < 302 then (if j = 301 then 0x800016cd8f8ee185a7007fd2f94e7048ef5 else 0) else (if j < 305 then (if j = 302 then 0x80001709828a59d677588112692e6b46713 else 0) else (if j = 305 then 0x8000164d7f931ce64b427ed2495e7444f0d else 0)))))) else (if j < 388 then (if j < 312 then (if j < 309 then (if j < 307 then (if j = 306 then 0x80001629509d0bd897d47fd1c9427142b28 else 0) else (if j = 307 then 0x801044de0c9fcdfffd607b1808a64766693 else 0)) else (if j < 310 then (if j = 309 then 0x8000185e7d94930891c287e38902596a969 else 0) else (if j = 310 then 0x8000196a8a919e866d528e24a8ae4b65d72 else 0))) else (if j < 384 then (if j < 348 then (if j = 312 then 0x8000194a6b9b1ed66d4e8de3f8ce4b65d74 else 0) else (if j = 348 then 0x800c64c6179ecbfffd7d7ad6f8ca53616a6 else 0)) else (if j < 385 then (if j = 384 then 0x80001a1d834928b7c2509c53266e6382261 else 0) else (if j < 386 then (if j = 385 then 0x80001a21a34da5a766649ed2e6564d85a68 else 0) else (if j = 386 then 0x80001991ae4ee5380e5899d3568e5186a5d else 0))))) else (if j < 433 then (if j < 420 then (if j < 397 then (if j = 388 then 0x800019c5764fa6b8b23e9a93d68a5c84652 else 0) else (if j = 397 then 0x803ffb9dcc605fb5d65cc89c976a166e16f else 0)) else (if j < 432 then (if j = 420 then 0x803ff9e540970aa73b889b18530518bd337 else 0) else (if j = 432 then 0x80001926b36be606896095d187d69346afb else 0))) else (if j < 435 then (if j < 434 then (if j = 433 then 0x8000189ec05ee85581c391d0b8469e42f00 else 0) else (if j = 434 then 0x8000198aa96b26e519a09450181aa544aff else 0)) else (if j < 436 then (if j = 435 then 0x800018de606ce75655b69191a8129a486ed else 0) else (if j < 437 then (if j = 436 then 0x800018a6b28626b37dca924e685eaa4370c else 0) else (if j = 437 then 0x80001882967f6455ada69350a81a9546efe else 0))))))) else (if j < 592 then (if j < 457 then (if j < 445 then (if j < 443 then (if j < 439 then (if j = 438 then 0x8000190a4985e4654dcb925098229b49aef else 0) else (if j = 439 then 0x8000187a6b7866b4fdf48f906862a0462f6 else 0)) else (if j < 444 then (if j = 443 then 0x803ff64e96b46476f9068753350e9d61f4f else 0) else (if j = 444 then 0x803ff6667cd35e97f0c28b94b4a6985ef55 else 0))) else (if j < 447 then (if j < 446 then (if j = 445 then 0x803ff6e68ec25e76e117885484dea35f348 else 0) else (if j = 446 then 0x803ff65620ce5f288d08905444aa945fb4c else 0)) else (if j < 448 then (if j = 447 then 0x803ff6e684c0a1f7b0bf8cd3052aaa56b59 else 0) else (if j < 456 then (if j = 448 then 0x803ff60e25e31db8c4cf95d4049aa25974a else 0) else (if j = 456 then 0x803ff75a4ed25b77fce8925414eead53f4b else 0))))) else (if j < 503 then (if j < 467 then (if j < 466 then (if j = 457 then 0x803ff5ea76d39ef6f51d8f53f4b6b05df39 else 0) else (if j = 466 then 0x80001985ba56e3c6f28c9c1336523d87677 else 0)) else (if j < 470 then (if j = 467 then 0x800019a98853e3d7d6889dd2e64a3f86679 else 0) else (if j = 470 then 0x8000192dc65620879aa39b92d65a2c8ba7b else 0))) else (if j < 505 then (if j < 504 then (if j = 503 then 0x803ff63a39ad25d7a9458c12951e9963343 else 0) else (if j = 504 then 0x803ff6d230b922d8410691d27536a65734f else 0)) else (if j < 506 then (if j = 505 then 0x803ff54239c72447b53491d2a4daa760b3a else 0) else (if j < 589 then (if j = 506 then 0x803ff5d691b5e535f9558ad28526b66132f else 0) else (if j = 589 then 0x800013ddfeaa251e48804e1b980226dc978 else 0)))))) else (if j < 668 then (if j < 663 then (if j < 661 then (if j < 659 then (if j = 592 then 0x80049355ebada31ffc59505c07d224db17d else 0) else (if j = 659 then 0x800017523b9f96868a685ce0c98d9c92e32 else 0)) else (if j < 662 then (if j = 661 then 0x8000171a469a5ab5b274616099659190e40 else 0) else (if j = 662 then 0x8000186a3dafd135da615aa059ad8f9563e else 0))) else (if j < 665 then (if j < 664 then (if j = 663 then 0x8000172638b050f612ab556009c19e9663e else 0) else (if j = 664 then 0x80001846589b5785ba446261095d8b8fa43 else 0)) else (if j < 666 then (if j = 665 then 0x800018a664a8d4a5c6125ee1298d8494238 else 0) else (if j < 667 then (if j = 666 then 0x8000184a73ac9055be545a61698d8b93e40 else 0) else (if j = 667 then 0x800018be969b1735161663e27939798ee44 else 0))))) else (if j < 764 then (if j < 710 then (if j < 669 then (if j = 668 then 0x8000177a779d5915de2e5fe2196d8891234 else 0) else (if j = 669 then 0x8000172242b114a50ea758dfe9b98f95a46 else 0)) else (if j < 711 then (if j = 710 then 0x803ff6c5c1de1a85462584909d69cd50689 else 0) else (if j < 763 then (if j = 711 then 0x80001af97c4d68069266a297d5d26967e8a else 0) else (if j = 763 then 0x80001d49f11769465e2fa316560e6f6d677 else 0)))) else (if j < 769 then (if j < 765 then (if j = 764 then 0x80070de2330067f65e399c58467a567265e else 0) else (if j = 765 then 0x800a9e0245006886561796d886ca507764a else 0)) else (if j < 772 then (if j = 769 then 0x80001c95b02ae706467aa397d5d26867e8a else 0) else (if j < 775 then (if j = 772 then 0x80001bc5e62866f6fe53a0169626686c682 else 0) else (if j = 775 then 0x80001b59cc422785f25a9ed815d6696be83 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 147 oHint uHint (147+k)) 624 12 := by
  decide +kernel


theorem checked : Rows 147 148 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row147

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
