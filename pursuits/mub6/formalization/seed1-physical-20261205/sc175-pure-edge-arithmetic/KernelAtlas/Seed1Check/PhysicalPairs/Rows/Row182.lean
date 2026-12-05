import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row182

private def oHint (j : Nat) : Nat := (if j < 506 then (if j < 436 then (if j < 429 then (if j < 426 then (if j < 424 then (if j = 423 then 0xc70be9c7ff67af1108b68762b707b72cd83 else 0) else (if j < 425 then (if j = 424 then 0xc60c9933ff666f50d0eb842456dbc72d570 else 0) else (if j = 425 then 0xc7ce59afff60edf1d0b780e047b3c12a59a else 0))) else (if j < 427 then (if j = 426 then 0xc9cef967ff5bafc1ccc47d6686ebb32cd7b else 0) else (if j < 428 then (if j = 427 then 0xcb8f399fff60b0f110c07a63472bc73397b else 0) else (if j = 428 then 0xcccd496bff6771a00ce6822616afc533551 else 0)))) else (if j < 432 then (if j < 430 then (if j = 429 then 0xc7d04917ff58ee8234dd7a657743b52b586 else 0) else (if j < 431 then (if j = 430 then 0xca106957ff5cafa18cd678228773cd30d84 else 0) else (if j = 431 then 0xca5018fbff5d7160f8f477a6f6afcc35161 else 0))) else (if j < 433 then (if j = 432 then 0xcbd36943ff4d6fc2e8c26da637a3ad2e592 else 0) else (if j < 434 then (if j = 433 then 0xce12690fff503091e0f875e73767b52f564 else 0) else (if j = 434 then 0xd0d3b967ff4db151d4e56e23e7fbc133976 else 0))))) else (if j < 448 then (if j < 445 then (if j < 443 then (if j = 436 then 0xd0906943ff5cb32074eb7427d6d7cc37150 else 0) else (if j < 444 then (if j = 443 then 0xcad74ffe1365a9559c4d71d9f957b77c0a5 else 0) else (if j = 444 then 0xc816affe3168e8f5343f745b48ef9d7a8c0 else 0))) else (if j < 446 then (if j = 445 then 0xc9173ffe2665e735187b76dac933967e8a4 else 0) else (if j < 447 then (if j = 446 then 0xc816affe1a6328b5486e821b08a79c758b5 else 0) else (if j = 447 then 0xcb585ffe2862e925b040701ac973a47a4b3 else 0)))) else (if j < 503 then (if j < 456 then (if j = 448 then 0xca580ffe2e5fe985305c7edaa8c79d740c3 else 0) else (if j < 457 then (if j = 456 then 0xca586ffe335f6745387d7c1b591f8978cb1 else 0) else (if j = 457 then 0xca593ffe265fa874e88a7759a93f9a7d8b3 else 0))) else (if j < 504 then (if j = 503 then 0xc9578ffdef5fa915cc837e19b91bac780a1 else 0) else (if j < 505 then (if j = 504 then 0xca587ffe0c5d68c5c4737cda992b9f758ab else 0) else (if j = 505 then 0xca191ffe055d29a568847c994913ab77cb3 else 0)))))) else (if j < 683 then (if j < 677 then (if j < 674 then (if j < 672 then (if j = 506 then 0xcc59effe025de8c568937598799bae7e89c else 0) else (if j < 673 then (if j = 672 then 0x4f748ffd0742978c4173ef52f341abd1550 else 0) else (if j = 673 then 0x4f71aeccfd54576c258bffd4629d9dba987 else 0))) else (if j < 675 then (if j = 674 then 0x48749f89294955cc7962ffd2a249b0ca168 else 0) else (if j < 676 then (if j = 675 then 0x47336ffce44c17ac4d6cf894626d8ace973 else 0) else (if j = 676 then 0x4cb3fffd223a582c396fead5b2c9c1d153d else 0)))) else (if j < 680 then (if j < 678 then (if j = 677 then 0x4db27f5d1e41579c5184ffd5b235bebdd5d else 0) else (if j < 679 then (if j = 678 then 0x516fff54c45099ebd59effd83235a3b1d7f else 0) else (if j = 679 then 0x4cb1affcd34359ac1d8cf89772559fc2563 else 0))) else (if j < 681 then (if j = 680 then 0x4f30afe0f43959ec0d9affd921e5c0b515b else 0) else (if j < 682 then (if j = 681 then 0x4a305eed0b4d988c1582ffd7f1d1a9b7582 else 0) else (if j = 682 then 0x44b2bffd0343184c4966f3d721fda0ce95f else 0))))) else (if j < 714 then (if j < 686 then (if j < 684 then (if j = 683 then 0x45331f69373f973c9d63ffd6f17dc3c5d54 else 0) else (if j < 685 then (if j = 684 then 0x56addffcbd3f9d6b41aceedbe28dbaac172 else 0) else (if j = 685 then 0x49714ffcf737d9ec4984f61991e1b2c3950 else 0))) else (if j < 687 then (if j = 686 then 0x41306f4d0349d91c6563ffda41059ebf57b else 0) else (if j < 713 then (if j = 687 then 0x3f333ffd1e39985cc151f5d9b121b7d293f else 0) else (if j = 713 then 0x4dae7f9cec411b4bb595ffdb9185b9ab978 else 0)))) else (if j < 717 then (if j < 715 then (if j = 714 then 0x58ebeffcce399fbad5a9e8dd52a9c3a4d7f else 0) else (if j < 716 then (if j = 715 then 0x4670ffc90e3099fcad7dffdbe0f5cbbd141 else 0) else (if j = 716 then 0x48af1ffce238db6c158dfa1b3181afba963 else 0))) else (if j < 718 then (if j = 717 then 0x442ecfa0e4411bac496fffdd10dda4b6574 else 0) else (if j < 723 then (if j = 718 then 0x4e2ddffcf52c9d5be996f2ddd1b9c3b015f else 0) else (if j = 723 then 0x492d8ffcdd339ebc256ffadf90edb5ae96a else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 500 then (if j < 326 then (if j < 226 then (if j < 208 then (if j < 194 then (if j < 193 then (if j = 190 then 0x803ff5b7558ad129b192ee1133e62c512c4 else 0) else (if j = 193 then 0x803ff3c72390d53a2dc6f813539a0b536a7 else 0)) else (if j < 200 then (if j = 194 then 0x803ff573387b164ae164f2d0f40a09552c1 else 0) else (if j < 204 then (if j = 200 then 0x800019e1715e29c64674c55673be7b66a7a else 0) else (if j = 204 then 0x80001a0d735065f77e92bf9744067167e76 else 0)))) else (if j < 217 then (if j < 212 then (if j = 208 then 0x80001ab5f9502515e6519fe5048a3d55a7b else 0) else (if j < 214 then (if j = 212 then 0x80001b89ee5623e5f21da6a5d4463753e72 else 0) else (if j = 214 then 0x80001c55eb5560c61e16ac27a3e22450a77 else 0))) else (if j < 222 then (if j = 217 then 0x80001865ed49e7aaa9b289e065e66698d94 else 0) else (if j < 223 then (if j = 222 then 0x800018125736eb2aad7096a364a26f96583 else 0) else (if j = 223 then 0x800018ca4332e80ad98e93e21526629b17c else 0))))) else (if j < 317 then (if j < 241 then (if j < 238 then (if j = 226 then 0x800018568c3fe75a11699aa334c25697582 else 0) else (if j = 238 then 0x800019def778155645cb5ea8aaed9395558 else 0)) else (if j < 265 then (if j = 241 then 0x800017ca8c595e88d5fc6f26aa01ad96d55 else 0) else (if j < 316 then (if j = 265 then 0x800014bf067828e8f11e6e276a11a99814b else 0) else (if j = 316 then 0x800017063683f67660f240dddc123294d9c else 0)))) else (if j < 322 then (if j < 320 then (if j = 317 then 0x8000169e388c3285fd443d1efc361b959a5 else 0) else (if j < 321 then (if j = 320 then 0x8000168e3c867034d9c93b5fdc221f941a5 else 0) else (if j = 321 then 0x800017360388f283f1e03c5e2c3e2e929af else 0))) else (if j < 324 then (if j = 322 then 0x800016a606932d538e4737df0c7e13945b7 else 0) else (if j < 325 then (if j = 324 then 0x8000160a1993e7e54e42381f8c6e0396db5 else 0) else (if j = 325 then 0x800017022a8ce4c4168f375fcc420f949bf else 0)))))) else (if j < 371 then (if j < 362 then (if j < 331 then (if j < 327 then (if j = 326 then 0x8000171e0993e8a28ab1325f0c9a16931ca else 0) else (if j = 327 then 0x80001641ed9be293cef630df3cc9f9969ce else 0)) else (if j < 360 then (if j = 331 then 0x80001749f89062042ac8355f1c520794dd5 else 0) else (if j < 361 then (if j = 360 then 0x8000161db38edf49723a619956be7095a6f else 0) else (if j = 361 then 0x800017755a8ddcf95a6d5e5a568e6b97677 else 0)))) else (if j < 367 then (if j < 364 then (if j = 362 then 0x80001619469963792e4c681966127795679 else 0) else (if j < 365 then (if j = 364 then 0x8000173d119962c862796ada45c67591e84 else 0) else (if j = 365 then 0x8000163d63906338a67267d8c63e7493685 else 0))) else (if j < 369 then (if j = 367 then 0x800017513b8c2308b666679a35f27894a78 else 0) else (if j < 370 then (if j = 369 then 0x80001715058ae2a902a262193626729768d else 0) else (if j = 370 then 0x800017349a9b26b842b56c99c56a7892a97 else 0))))) else (if j < 417 then (if j < 378 then (if j < 377 then (if j = 371 then 0x8000158cd4a3a8e8ba806f18658e7e93290 else 0) else (if j = 377 then 0x800016dd1693a757c6817119a5727d90687 else 0)) else (if j < 397 then (if j = 378 then 0x800015392792a6c92e8a6a1935da6c96a88 else 0) else (if j < 416 then (if j = 397 then 0x803998bdda31dc6ffd6c5405ed09dae01b7 else 0) else (if j = 416 then 0x8000165e1096e0d31b2c2d607cadff955ce else 0)))) else (if j < 494 then (if j < 491 then (if j = 417 then 0x8000160a299f586403542ae06ce9ef989cd else 0) else (if j < 492 then (if j = 491 then 0x8000165a2dc7184709e076142d25956c654 else 0) else (if j = 492 then 0x800016f63ab69606de1b75956c8da16c25e else 0))) else (if j < 497 then (if j = 494 then 0x8000162601cc15d72a247513dd25926b264 else 0) else (if j < 498 then (if j = 497 then 0x800015da56b71866ca2278169c499a6be59 else 0) else (if j = 498 then 0x8000165dd7b797b8a21474d63c31997165d else 0))))))) else (if j < 549 then (if j < 535 then (if j < 526 then (if j < 502 then (if j < 501 then (if j = 500 then 0x800015760bbadb472e2f7755cc71906ea5e else 0) else (if j = 501 then 0x8000151e0cbcd8783e2777571c15926ee5c else 0)) else (if j < 510 then (if j = 502 then 0x800015ce09b3d707ba5876970be9996da6b else 0) else (if j < 520 then (if j = 510 then 0x803ff6c13a5f975be736071fbc35d879f26 else 0) else (if j = 520 then 0x8004d1fbff932049a4d457b507325f6a579 else 0)))) else (if j < 532 then (if j < 529 then (if j = 526 then 0x800013c3729be47844de523557666b69178 else 0) else (if j < 531 then (if j = 529 then 0x800013a3439926a850f754f307926d6bd7c else 0) else (if j = 531 then 0x800013fff77f60593cbfb2d259669365985 else 0))) else (if j < 533 then (if j = 532 then 0x800014675f85e3d88915ae52c94e8b68594 else 0) else (if j < 534 then (if j = 533 then 0x8000138b8d7c62197d24a813e97a8b6bd81 else 0) else (if j = 534 then 0x800014b3ad7b9e893d07b0d2495a8568992 else 0))))) else (if j < 541 then (if j < 538 then (if j < 537 then (if j = 535 then 0x8000157bb2911cf7e4e7be11191a7c611a9 else 0) else (if j = 537 then 0x80001dd91486de954a21d14e28de5852203 else 0)) else (if j < 539 then (if j = 538 then 0x80001c85157ea3159a3ac04fa8ea6055a15 else 0) else (if j < 540 then (if j = 539 then 0x80001cf1038ba285760fc5cfb8fe6053203 else 0) else (if j = 540 then 0x80001ca1458d21550a07c44f590a5b56e01 else 0)))) else (if j < 544 then (if j < 542 then (if j = 541 then 0x80001bc8e68424d6463ab6d1190e625561a else 0) else (if j < 543 then (if j = 542 then 0x80001b352b89a5d5b219b2d0d92a6859611 else 0) else (if j = 543 then 0x8000151ef878e5090950a353c96a856ed96 else 0))) else (if j < 546 then (if j = 544 then 0x800014c3167f65f90d1ea554696e8a6c188 else 0) else (if j < 547 then (if j = 546 then 0x800015937884e228b0c8b191d95e896599e else 0) else (if j = 547 then 0x800015cf218b61d7c135b411c9327a669ad else 0)))))) else (if j < 744 then (if j < 600 then (if j < 551 then (if j < 550 then (if j = 549 then 0x800014f6fd9463e79555af92f93a75679aa else 0) else (if j = 550 then 0x800014eb2387a0b8815cacd35946756a5a0 else 0)) else (if j < 556 then (if j = 551 then 0x8000169f4888dc782122b81149327464db2 else 0) else (if j < 566 then (if j = 556 then 0x80001b01198066666628b01109226a58a1c else 0) else (if j = 566 then 0x80001a35737724e75e016da7185a94561d7 else 0)))) else (if j < 741 then (if j < 670 then (if j = 600 then 0x8000137b54a0a3c811115573b79e626a97b else 0) else (if j < 671 then (if j = 670 then 0x803b6c926e77e0128de8ffc96881ff529fe else 0) else (if j = 671 then 0x803f5bf689576c3291b4ffc589c9f44d607 else 0))) else (if j < 742 then (if j = 741 then 0x803eb7f563babb825968004befeb5b8cdbb else 0) else (if j < 743 then (if j = 742 then 0x803ff82924ab7bd2a5be00cc3fa785879ae else 0) else (if j = 743 then 0x803c986d79b9b9a3890b004d6fd7428b9c7 else 0))))) else (if j < 759 then (if j < 754 then (if j < 753 then (if j = 744 then 0x803eb8c542af7b40e9e0004bffeb628cdb0 else 0) else (if j = 753 then 0x803f4701ccb97bc59c6f004d1faf67871c7 else 0)) else (if j < 756 then (if j = 754 then 0x803ff53a07b83b45c0ab018b7fe77b879b8 else 0) else (if j < 758 then (if j = 756 then 0x803ff5adeaa9fb94fd0e04cb9fa393855a9 else 0) else (if j = 758 then 0x803d27e560b238e269b6024bafff598cdb3 else 0)))) else (if j < 767 then (if j < 760 then (if j = 759 then 0x803d8755b4b1b9735945014c6fff5f8b1ae else 0) else (if j < 762 then (if j = 760 then 0x803ff60df4a73b67346c078dff0f8a805bc else 0) else (if j = 762 then 0x803fd5562caf39579c4d004dffc37883db3 else 0))) else (if j < 774 then (if j = 767 then 0x8039f59d8586bff63d6a681a570fb864dab else 0) else (if j < 780 then (if j = 774 then 0x800014e20aad5a1bb98565e1a945c7aad94 else 0) else (if j = 780 then 0x803925c15a8c7ff509c3665d06b3a666da8 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 182 oHint uHint (182+k)) 592 9 := by
  decide +kernel


theorem checked : Rows 182 183 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row182

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
