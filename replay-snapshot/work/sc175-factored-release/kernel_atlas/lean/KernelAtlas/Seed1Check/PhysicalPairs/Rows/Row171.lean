import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row171

private def oHint (j : Nat) : Nat := (if j < 680 then (if j < 672 then (if j < 443 then (if j < 425 then (if j < 424 then (if j = 423 then 0xc41577bbff572fa28d17532fe6ff504ad79 else 0) else (if j = 424 then 0xc355c74bff572f626d3e557086bf634916a else 0)) else (if j < 428 then (if j = 425 then 0xc45747a7ff532e1319214c2dc7ab5b4898b else 0) else (if j = 428 then 0xc656f79bff50f212093254b346235c4f557 else 0))) else (if j < 447 then (if j < 445 then (if j = 443 then 0xca1beffdfb5969659c967a6027ab8e8608c else 0) else (if j = 445 then 0xc89bbffe0d5967a51cbe7ee0d787708888d else 0)) else (if j < 503 then (if j = 447 then 0xc9dcfffe13542935c08a7960f7a37c8589a else 0) else (if j = 503 then 0xc89c1ffddd546915ccc2849e97c7888248b else 0)))) else (if j < 676 then (if j < 674 then (if j < 673 then (if j = 672 then 0x4eb15ffcbe5499ebc16fed1512c9b3c856c else 0) else (if j = 673 then 0x4f6f8f24b461d9ebad80ffd51221b4b419b else 0)) else (if j < 675 then (if j = 674 then 0x47b16fe4d25a182bd564ffd3e1c9bac1d87 else 0) else (if j = 675 then 0x48300ffc9f5c5a4bc16af5d5e2159bc4191 else 0))) else (if j < 678 then (if j < 677 then (if j = 676 then 0x4d700ffcd94d5a5b7d7be8d76279c8c5565 else 0) else (if j = 677 then 0x4e2fbfbcd250d9db9588ffd631d1d1b597b else 0)) else (if j < 679 then (if j = 678 then 0x532e0fac885bdc6b4595ffd841c5c5aa992 else 0) else (if j = 679 then 0x4f6e9ffc9a525c2b758df4d8321dbab8180 else 0))))) else (if j < 713 then (if j < 684 then (if j < 682 then (if j < 681 then (if j = 680 then 0x51edeffcc546dc1b419ffed8f1a1dbab97c else 0) else (if j = 681 then 0x4bedaf50cb591adb5d86ffd7c185c1ae9a0 else 0)) else (if j < 683 then (if j = 682 then 0x472ebffcc1535aab8176f0d821d9afc1989 else 0) else (if j = 683 then 0x46af3fc4eb4ed95ba978ffd73139cdba182 else 0))) else (if j < 686 then (if j < 685 then (if j = 684 then 0x59ebbffca2495f6a9daaed9bb245dca398a else 0) else (if j = 685 then 0x4cadbffcc3471c1b6d93f3d9b1c5c6b717a else 0)) else (if j < 687 then (if j = 686 then 0x44acdfa0ca545b4b8577ffd980e9b2b35a6 else 0) else (if j = 687 then 0x436e2ffcdf4a9a6ba576f419f125bec157d else 0)))) else (if j < 717 then (if j < 715 then (if j < 714 then (if j = 713 then 0x512bdfb4d4495d4ae99affda8155d6a219b else 0) else (if j = 714 then 0x5baa4ffcc53f616a4da3eb1cb245e39d195 else 0)) else (if j < 716 then (if j = 715 then 0x4aaccfb4ef3e5bab9d97ffdaf0e5d9ae57d else 0) else (if j = 716 then 0x4cac1ffcbe43dd7b4d98fa1a9159caaed8a else 0))) else (if j < 719 then (if j < 718 then (if j = 717 then 0x492b5fb0cc499d7b5d82ffdba0d5bea99a3 else 0) else (if j = 718 then 0x50ab2ffcea339e9b39a0f91c6155d7a598a else 0)) else (if j < 723 then (if j = 719 then 0x4b2abdb0fc5ada8bb9a2ffdcb095dfa4997 else 0) else (if j = 723 then 0x4d6a6facec3a1fbb597dffdd40c1cda1d9e else 0))))))

private def uHint (j : Nat) : Nat := (if j < 416 then (if j < 226 then (if j < 212 then (if j < 207 then (if j < 204 then (if j < 201 then (if j = 200 then 0x800119c94865a9b6b662f21ba006885e671 else 0) else (if j = 201 then 0x800019e1a557e5774659eadb70ce745e673 else 0)) else (if j < 205 then (if j = 204 then 0x80005a09485625980683eedce006815fa6b else 0) else (if j = 205 then 0x80001a6d6f65e4075e43f21b20826e61a67 else 0))) else (if j < 209 then (if j < 208 then (if j = 207 then 0x8002fb220658e116163ad5ed70062a48a7f else 0) else (if j = 208 then 0x80045b6dff582275a636d8ecb0062b48a7f else 0)) else (if j < 210 then (if j = 209 then 0x8004ab7e1d665dc5ee15d8add0061b4ae76 else 0) else (if j < 211 then (if j = 210 then 0x8005cbce15665f257e0edb6d20061a4a677 else 0) else (if j = 211 then 0x80049bf5db5e21863a0cdaacc0062a48a78 else 0))))) else (if j < 220 then (if j < 216 then (if j < 215 then (if j = 212 then 0x80058c0df55f2185d1ffde2c70062548676 else 0) else (if j = 215 then 0x800017fe7d44e6ca4975cce940aa5f8b980 else 0)) else (if j < 217 then (if j = 216 then 0x8000176a3f4ca64a6db8c4a90136628a986 else 0) else (if j = 217 then 0x800017ca4437e94b0d97cbea604e738c574 else 0))) else (if j < 223 then (if j < 222 then (if j = 220 then 0x80001816bc446769b14cd369406e6088182 else 0) else (if j = 222 then 0x8003a75a9a302b6ab96dd0eac006778757c else 0)) else (if j < 224 then (if j = 223 then 0x800178228727693b0982d22ab0066e8d169 else 0) else (if j < 225 then (if j = 224 then 0x8000183a6a3b64aa9daccae910fa5d8d573 else 0) else (if j = 225 then 0x8000178e6632684addb5c3e8418a6d8d16b else 0)))))) else (if j < 347 then (if j < 265 then (if j < 238 then (if j < 228 then (if j = 226 then 0x800067bed73268da4953d7e9c006678a571 else 0) else (if j = 228 then 0x800017f68f37288a3585cf29d0826f88575 else 0)) else (if j < 241 then (if j = 238 then 0x80001a0f33701525e9bd647408ad7f9b519 else 0) else (if j = 241 then 0x800017c2bc4cdf18c1fc7eb08759a697d27 else 0))) else (if j < 322 then (if j < 321 then (if j = 265 then 0x8000142f4d6b6b38d51087741635a59551e else 0) else (if j = 321 then 0x8000170a0b84efe45e025c71b6660a8b9a8 else 0)) else (if j < 326 then (if j = 322 then 0x800016820b8e6b541e5a5a32c681ee8d1b0 else 0) else (if j < 327 then (if j = 326 then 0x800016ee0e8e66d356b758b3264df18b5c3 else 0) else (if j = 327 then 0x8000161df196615496f25632f6b5d28edc7 else 0))))) else (if j < 404 then (if j < 378 then (if j < 360 then (if j = 347 then 0x8033babea44f953991a9f12a6005cc5f642 else 0) else (if j = 360 then 0x800016ad9f9320b8f221aca3d046957c674 else 0)) else (if j < 397 then (if j = 378 then 0x800015c1109ae7e89a72ab9da12e9b7da97 else 0) else (if j < 403 then (if j = 397 then 0x8037c84db63a9c1ffd8d5ad51a79aadf581 else 0) else (if j = 403 then 0x803ff755a646260fdd026cf7e0ed98ecd4d else 0)))) else (if j < 410 then (if j < 409 then (if j = 404 then 0x803ff7d1bf46658fe8cd6e78f071a2e7d5f else 0) else (if j = 409 then 0x803e688d8c49a00ffd1c727740adade3960 else 0)) else (if j < 412 then (if j = 410 then 0x803e08cda5495fdffcf570b770a9b5de971 else 0) else (if j < 414 then (if j = 412 then 0x803d38597c5cd76ffd7d7a35a075bde295d else 0) else (if j = 414 then 0x803e37f163629e9ffd236f36210da2e7d62 else 0))))))) else (if j < 539 then (if j < 496 then (if j < 489 then (if j < 487 then (if j < 417 then (if j = 416 then 0x8000162e13911fb3f7265434566dd88e1c7 else 0) else (if j = 417 then 0x800015de29991835033b4ff3e6e5c891dc2 else 0)) else (if j < 488 then (if j = 487 then 0x800015862ce4923781e57c602aa55d6d64c else 0) else (if j = 488 then 0x800015de5dc6958721f58121a9ad716de4b else 0))) else (if j < 493 then (if j < 490 then (if j = 489 then 0x800016ae0dc014b835f57fa1e9557a7164c else 0) else (if j = 490 then 0x8000153216cf157885f0802219816a7164b else 0)) else (if j < 494 then (if j = 493 then 0x800015e22cac56986a2c82e3d8558272a54 else 0) else (if j < 495 then (if j = 494 then 0x800015c606bbd8179637826249097370a58 else 0) else (if j = 495 then 0x8000149638ca18874e238221e985646f653 else 0))))) else (if j < 529 then (if j < 510 then (if j < 499 then (if j = 496 then 0x800014d22bd29387aa3981e20975676d25b else 0) else (if j = 499 then 0x80001549dbbfd578fe4181a318ad7472e5a else 0)) else (if j < 527 then (if j = 510 then 0x803ff621bb774f2aa7492b765559b477710 else 0) else (if j < 528 then (if j = 527 then 0x8000f3736f92e358f10384bff23a7f5fd5d else 0) else (if j = 528 then 0x800243b75e902378a51e83fff23e7f6015f else 0)))) else (if j < 531 then (if j < 530 then (if j = 529 then 0x800353bf6d98a52830ec84bff24a835c563 else 0) else (if j = 530 then 0x800072af5699e5383d3c853ff25a845e156 else 0)) else (if j < 532 then (if j = 531 then 0x8000139ff9815fe94ccfb99b86d68d6597f else 0) else (if j < 533 then (if j = 532 then 0x8000142b598723789d26b45b76ea856858e else 0) else (if j = 533 then 0x80001347867ea1b98d34ae1cb712836c979 else 0)))))) else (if j < 741 then (if j < 602 then (if j < 599 then (if j < 546 then (if j = 539 then 0x80001d10f88c61e56a1bd352478e5d4f610 else 0) else (if j = 546 then 0x800015636c85e1c8c0ddb71ad6e6816659b else 0)) else (if j < 601 then (if j = 599 then 0x800154934894a1688914857ff2267a5f967 else 0) else (if j = 601 then 0x800014b7119464f80d26843eb266815fd68 else 0))) else (if j < 606 then (if j < 605 then (if j = 602 then 0x8001e403409a21a7f14a85fff23a795e964 else 0) else (if j = 605 then 0x800053f7239fa637253a85bff24a865b961 else 0)) else (if j < 670 then (if j = 606 then 0x800014cb06a124873d33863f22627e5c56b else 0) else (if j < 671 then (if j = 670 then 0x803ecc6ab3762260c5ffffc23a39bf56634 else 0) else (if j = 671 then 0x803ffb2abd546ed1d9c4f0c18ba9a257635 else 0))))) else (if j < 754 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803fd7913fb7fff2496d0e252a7b7587549 else 0) else (if j = 742 then 0x803ff7cd07a4bf02d9cd1425e9e79781140 else 0)) else (if j < 744 then (if j = 743 then 0x803fc8294dba7ff334f305a68aab7186d50 else 0) else (if j < 753 then (if j = 744 then 0x803ff88d1cab7fd099f006243b137e8a13d else 0) else (if j = 753 then 0x803ff675b7b3ff5624621ba78943807d55c else 0)))) else (if j < 761 then (if j < 760 then (if j = 754 then 0x803ff479f9affde680af24a738eb8c7cd4b else 0) else (if j = 760 then 0x803ff571e79c7e18006e2c68a80ba274557 else 0)) else (if j < 773 then (if j = 761 then 0x803ff5d217b0fe971c071de7b9237d7cd5e else 0) else (if j < 774 then (if j = 773 then 0x800015521ea8975bd18b8fefd42dc3a1579 else 0) else (if j = 774 then 0x8000142de4bb19dc218890f0c40dc7a096f else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 171 oHint uHint (171+k)) 608 4 := by
  decide +kernel


theorem checked : Rows 171 172 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row171

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
