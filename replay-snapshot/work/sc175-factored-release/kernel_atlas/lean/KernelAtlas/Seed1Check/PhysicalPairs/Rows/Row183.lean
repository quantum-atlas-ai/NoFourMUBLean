import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row183

private def oHint (j : Nat) : Nat := (if j < 674 then (if j < 445 then (if j < 428 then (if j < 425 then (if j < 424 then (if j = 423 then 0xc14e39d7ff5c6e3188ce852376abad2d59e else 0) else (if j = 424 then 0xc10ea957ff5bae514cff81650687c02dd8a else 0)) else (if j < 426 then (if j = 425 then 0xc2d089abff56ed2240d37f20e75bb82adb3 else 0) else (if j < 427 then (if j = 426 then 0xc510b987ff51eef234d77b2676c3af2d191 else 0) else (if j = 427 then 0xc6d129abff56701194d37a22f70bbf33195 else 0)))) else (if j < 430 then (if j < 429 then (if j = 428 then 0xc74f5997ff5b70b09cf88026267bbd3356d else 0) else (if j = 429 then 0xc391f933ff4fadc294ef78258717b32bd99 else 0)) else (if j < 443 then (if j = 430 then 0xc5924967ff52eed204e977626747c630d9b else 0) else (if j < 444 then (if j = 443 then 0xc717cffdf9666785f46e865499d7967bcaa else 0) else (if j = 444 then 0xc4174ffe1668e7358c638895c97b797a8c7 else 0))))) else (if j < 503 then (if j < 447 then (if j < 446 then (if j = 445 then 0xc597bffe0c66658578988a9579b7757e4a9 else 0) else (if j = 446 then 0xc4171ffe0363e6e5988e949659137b750bc else 0)) else (if j < 456 then (if j = 447 then 0xc758effe0c63a7560463851529fb807a4b9 else 0) else (if j < 457 then (if j = 456 then 0xc658dffe1a6065a5889c8f96399766788b8 else 0) else (if j = 457 then 0xc6199ffe0e6026a544a98bd499ab767ccbb else 0)))) else (if j < 506 then (if j < 504 then (if j = 503 then 0xc597cffddb616746109f90d5597390774a5 else 0) else (if j = 504 then 0xc698cffdf65f26f608929015e9937f754b1 else 0)) else (if j < 672 then (if j = 506 then 0xc85a2ffded5f26f5bcae89d3b9f38f7dca2 else 0) else (if j < 673 then (if j = 672 then 0x57b32ffd153b9a5bc571ddd673cdbbcd13b else 0) else (if j = 673 then 0x51f2affce546196c0978f8573289a5bfd60 else 0)))))) else (if j < 684 then (if j < 679 then (if j < 676 then (if j < 675 then (if j = 674 then 0x4f342ffd2d3d988c1d58f055e2b1bfca548 else 0) else (if j = 675 then 0x50320ffcfc43da5bc16be417e3219cca95e else 0)) else (if j < 677 then (if j = 676 then 0x5472fffd3331daabe16ddb188365cfced24 else 0) else (if j < 678 then (if j = 677 then 0x53725ffd1d351a2bf97cf018e295ccbf53d else 0) else (if j = 678 then 0x572f8ffcc445dc6b5997ec9ba2adb2b3164 else 0)))) else (if j < 681 then (if j < 680 then (if j = 679 then 0x55304ffceb3bdc2b918be21ad319b1bf551 else 0) else (if j = 680 then 0x582f4ffd07321cbb5d9be5dc92c9d1b3149 else 0)) else (if j < 682 then (if j = 681 then 0x4c713ffd033d5a7bf570f61a81edafbd15b else 0) else (if j < 683 then (if j = 682 then 0x4cf1cffd1d39dabbe563e159f2bdafccd46 else 0) else (if j = 683 then 0x4a336ffd3e30d98c7155f2d971e5cec952d else 0))))) else (if j < 714 then (if j < 686 then (if j < 685 then (if j = 684 then 0x5eac8ffcd8399f9a9daed65ec375c9aa565 else 0) else (if j = 685 then 0x51305ffd102f9c3bd983e1dc42b1bfc253b else 0)) else (if j < 687 then (if j = 686 then 0x44710ffd103a5b0c4950f39c8165a3c4d54 else 0) else (if j < 713 then (if j = 687 then 0x46f2dffd392edabc814ae55be1edc4d2d1d else 0) else (if j = 713 then 0x54adbffcfe36ddab1d92e91e425dc4ac963 else 0)))) else (if j < 717 then (if j < 715 then (if j = 714 then 0x606aaffce734a1ba29aed09fd3a1cea3d73 else 0) else (if j < 716 then (if j = 715 then 0x4db08ffd23255c4c5179ec9e21cdd5be524 else 0) else (if j = 716 then 0x50ae3ffcfe309dab958de3ddd269bbb9d51 else 0))) else (if j < 718 then (if j = 717 then 0x496ebffcfd349d8c0165eedf2191a9b9d58 else 0) else (if j < 723 then (if j = 718 then 0x556cfffd11251f4b6997dddfb2b1cab054f else 0) else (if j = 723 then 0x502ccffd002b606ba56ee5613201b9afd56 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 533 then (if j < 346 then (if j < 241 then (if j < 217 then (if j < 200 then (if j < 194 then (if j = 193 then 0x803ff383388bd6d9b5dbf9d4d31a054aece else 0) else (if j = 194 then 0x803ff52f4e7517da6d79f911b389ff4baeb else 0)) else (if j < 204 then (if j = 200 then 0x80001a09795e29164e6acb96439a7164a7f else 0) else (if j = 204 then 0x80001a357a50a5578688c6d6e3e26765e7b else 0))) else (if j < 223 then (if j < 222 then (if j = 217 then 0x8000188a0148669a95b09cde35de4a96593 else 0) else (if j = 222 then 0x8000182e6936e9da9172a6a164ae5593d83 else 0)) else (if j < 226 then (if j = 223 then 0x800018e65432a6cac58fa5600526469897b else 0) else (if j < 238 then (if j = 226 then 0x8000187a9e3f2629fd68a9a204a63d94982 else 0) else (if j = 238 then 0x80001a1af278d51635c766a67b997299942 else 0))))) else (if j < 321 then (if j < 317 then (if j < 316 then (if j = 241 then 0x800017de8058deb8edfd77241ab58e9a943 else 0) else (if j = 316 then 0x800016fa2f84b5a68cfd60d69c96119199b else 0)) else (if j < 320 then (if j = 317 then 0x8000169a308cb22605515c97bcc9f7931a2 else 0) else (if j = 320 then 0x800016863387afc505cb5ad88cb9fd919a2 else 0))) else (if j < 324 then (if j < 322 then (if j = 321 then 0x8000171dfe8a320449d95d166cd60a8f9ae else 0) else (if j = 322 then 0x800016960093ed53d23f57977d25ed921b5 else 0)) else (if j < 326 then (if j = 324 then 0x8000161211942835464457187d0ddd949b1 else 0) else (if j < 327 then (if j = 326 then 0x800017060394a8d2eaa052d74d3df0909c8 else 0) else (if j = 327 then 0x80001635e99c6343fee64f980d6dd2949ca else 0)))))) else (if j < 377 then (if j < 365 then (if j < 362 then (if j < 361 then (if j = 346 then 0x803baa9f2f2a8aa9fa46ed3050055870a25 else 0) else (if j = 361 then 0x80001759648edd59426771d6b7264793a71 else 0)) else (if j < 364 then (if j = 362 then 0x8000160d5199a34922497a1626a65291a74 else 0) else (if j = 364 then 0x800017211f99a2c85a747d16c66a4f8ea7d else 0))) else (if j < 369 then (if j < 367 then (if j = 365 then 0x800016396c9123189a6c7a9596c24f8fa7e else 0) else (if j = 367 then 0x8000173d488d22e8a2607a96d68a5290e71 else 0)) else (if j < 370 then (if j = 369 then 0x80001701138c6298ea9a765586ba4b93a86 else 0) else (if j < 371 then (if j = 370 then 0x80001718ad9be67836ad7f162612518f68f else 0) else (if j = 371 then 0x80001580e4a3e868b27b80d51626578fe8b else 0))))) else (if j < 510 then (if j < 397 then (if j < 378 then (if j = 377 then 0x800016d1249426f7c27b8156d5fe5a8d27f else 0) else (if j = 378 then 0x8000153d3493e6591e837317f62e5a93a82 else 0)) else (if j < 416 then (if j = 397 then 0x803b08f9e0335c6ff15678c01cd5adda5d0 else 0) else (if j < 417 then (if j = 416 then 0x8000164e0997e18363164c592d55d9935c9 else 0) else (if j = 417 then 0x8000160a219f99941f4249596d85c9965c8 else 0)))) else (if j < 524 then (if j < 520 then (if j = 510 then 0x803ff6612d58192bff5622d88d159c76f39 else 0) else (if j = 520 then 0x8002f1b3ff952059c4d55b7307ea4a6fd5b else 0)) else (if j < 531 then (if j = 524 then 0x8000121fbfa123d8b4d258f3582a536cd55 else 0) else (if j < 532 then (if j = 531 then 0x8000d45fff809ea8f8c5d4cdf9266e5a5a2 else 0) else (if j = 532 then 0x8000149b728822884913d04de9266b5d1af else 0))))))) else (if j < 558 then (if j < 544 then (if j < 539 then (if j < 537 then (if j < 536 then (if j = 533 then 0x800013c3a17da0794d23ca4f095a6a60998 else 0) else (if j = 536 then 0x8000170ee09b1e765d74ce51e8b66658dad else 0)) else (if j < 538 then (if j = 537 then 0x80001eb908885d04fa1aefca08ba454a605 else 0) else (if j = 538 then 0x80001d65107f2155562fdf0b98ca4b4ee13 else 0))) else (if j < 541 then (if j < 540 then (if j = 539 then 0x80001dd1048c20b53dffe50bb8da494c600 else 0) else (if j = 540 then 0x80001d8d3e8ddfc4bdfce38b48e2474fa00 else 0)) else (if j < 542 then (if j = 541 then 0x80001ca8e783e2f6122cd5cd08f64a4f215 else 0) else (if j < 543 then (if j = 542 then 0x80001c152a8a24356e0ad24cb90a515320b else 0) else (if j = 543 then 0x8000154b087a63c8d54fc40ec95668641ad else 0))))) else (if j < 550 then (if j < 546 then (if j < 545 then (if j = 544 then 0x800014fb258124c8d11dc110893e74619a0 else 0) else (if j = 545 then 0x80001542ba8a25a7e57ec14f793e62645bb else 0)) else (if j < 547 then (if j = 546 then 0x800015cf8c86e0a874c3d40ce92e6a59db9 else 0) else (if j < 549 then (if j = 547 then 0x80001603338e20877932d5ccb90e5c5b9c8 else 0) else (if j = 549 then 0x8000151f0f9722a74953cece4922575d1c4 else 0)))) else (if j < 554 then (if j < 551 then (if j = 550 then 0x8000151b3789df38495acd8e7932585f9b8 else 0) else (if j = 551 then 0x800016e75b8b5ac7e11eda8c290e57595cb else 0)) else (if j < 555 then (if j = 554 then 0x80001d092a8720858e0de00b28ea485020c else 0) else (if j < 556 then (if j = 555 then 0x80001cad4e91a07561e1de0b89064651e01 else 0) else (if j = 556 then 0x80001bdd1380e4d6221dcf0cd9065352617 else 0)))))) else (if j < 744 then (if j < 670 then (if j < 566 then (if j < 561 then (if j = 558 then 0x80001b815690e32595eece8d292a4956207 else 0) else (if j = 561 then 0x80001c710b8aa1d63a03d78cb906475060e else 0)) else (if j < 569 then (if j = 566 then 0x80001a2d6e7a64675e037d62a8f26c5a5d0 else 0) else (if j = 569 then 0x80001c5d817edd9699f0816538ae66579bb else 0))) else (if j < 741 then (if j < 671 then (if j = 670 then 0x803a4c8a5c7d9e62b1f5ffcc17bdf951211 else 0) else (if j = 671 then 0x803d1bea6f60e992c9c7ffc928c9eb4da16 else 0)) else (if j < 742 then (if j = 741 then 0x803d27d172ba3a32717332832fff25881c0 else 0) else (if j < 743 then (if j = 742 then 0x803f47fd2ead3b4295c332c22fff59825b1 else 0) else (if j = 743 then 0x803b383d85b978a391192fc4cfff10871ca else 0))))) else (if j < 759 then (if j < 754 then (if j < 753 then (if j = 744 then 0x803d68954fafba110de832432fff3087db5 else 0) else (if j = 753 then 0x803dd6e1d7ba3ac5807e3043afff34831ca else 0)) else (if j < 756 then (if j = 754 then 0x803d95460fb7f985b4c036427fff3a83dbd else 0) else (if j < 758 then (if j = 756 then 0x803ea591f4ad3aa4f10f37818fff5e811ac else 0) else (if j = 758 then 0x803b97bd70b1f78299bc35c31fff21879b9 else 0)))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x803be725c2b27833894830046fff30869b3 else 0) else (if j = 760 then 0x803ff5ddfeac3bc7006333c2bfdb697c9bc else 0)) else (if j < 773 then (if j = 761 then 0x803c466223b6791658493343dfff21839ce else 0) else (if j < 774 then (if j = 773 then 0x800015fe4a99578b8983791aaa5994add9a else 0) else (if j = 774 then 0x800014ee11ac997bcd82791c6a1996ad190 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 183 oHint uHint (183+k)) 592 8 := by
  decide +kernel


theorem checked : Rows 183 184 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row183

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
