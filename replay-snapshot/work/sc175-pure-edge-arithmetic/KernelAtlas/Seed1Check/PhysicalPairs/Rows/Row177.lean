import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row177

private def oHint (j : Nat) : Nat := (if j < 676 then (if j < 443 then (if j < 427 then (if j < 425 then (if j < 424 then (if j = 423 then 0xc19317d7ff5eae023d20596df74f5b4756e else 0) else (if j = 424 then 0xc093675fff5e6df221465c2ea6ff6d45d60 else 0)) else (if j < 426 then (if j = 425 then 0xc21507bbff59ecb2d52852ec17db6745181 else 0) else (if j = 426 then 0xc31557abff532ef2e52057b086e75e4596a else 0))) else (if j < 429 then (if j < 428 then (if j = 427 then 0xc2d5f7d3ff55ef62792052aec717644d56a else 0) else (if j = 428 then 0xc49457b3ff5ab051a9385b7096ab654c148 else 0)) else (if j < 430 then (if j = 429 then 0xc1d63767ff52ad833136572f372b6643173 else 0) else (if j < 431 then (if j = 430 then 0xc216c797ff54adf2cd34522d87576f4a172 else 0) else (if j = 431 then 0xc1d65767ff53efb271405870867f704c157 else 0))))) else (if j < 504 then (if j < 445 then (if j < 444 then (if j = 443 then 0xc81b2ffdfb59e8c5cc906e9fd87b948a876 else 0) else (if j = 444 then 0xc4daaffe185be8b55c856fa1580f788a492 else 0)) else (if j < 447 then (if j = 445 then 0xc69b0ffe0f59e70548b87220a863768d475 else 0) else (if j < 503 then (if j = 447 then 0xc7dc3ffe1654e895e8836ce0b877828a083 else 0) else (if j = 503 then 0xc69b4ffdde546895f4be791ec86f8f86473 else 0)))) else (if j < 673 then (if j < 672 then (if j = 504 then 0xc71c2ffe024fa845f0b0785fb85f838547d else 0) else (if j = 672 then 0x4d33effcb34dd95c7170ecd463a591ce14e else 0)) else (if j < 674 then (if j = 673 then 0x4d720f24a75ad95c757effd453118eb917f else 0) else (if j < 675 then (if j = 674 then 0x45b43fd4c45397acad5fffd352a998c7167 else 0) else (if j = 675 then 0x4632affc8f56d9bc796af59562f574c9d75 else 0)))))) else (if j < 686 then (if j < 681 then (if j < 678 then (if j < 677 then (if j = 676 then 0x4c329ffcce471a4c2175e9170331adca543 else 0) else (if j = 677 then 0x4cf23facc749d9bc5d81ffd5b2adb4b9d59 else 0)) else (if j < 679 then (if j = 678 then 0x51305fac7d54dc1c0591ffd762bda1aed76 else 0) else (if j < 680 then (if j = 679 then 0x4df0fffc8d4c5bfc1d8af4d7a2f999bc563 else 0) else (if j = 680 then 0x50304ffcb83f9c1c0596ff585281beaf95a else 0)))) else (if j < 683 then (if j < 682 then (if j = 681 then 0x4a301f44bc539aac217fffd7525da1b2982 else 0) else (if j = 682 then 0x45715ffcb14e5a8c2d6ff117e29590c696a else 0)) else (if j < 684 then (if j = 683 then 0x44f20fbcdb48d96c756cffd711fdb2be95c else 0) else (if j < 685 then (if j = 684 then 0x582dbffc9a42df4b49a4ee5ad31dbda756f else 0) else (if j = 685 then 0x4b301ffcb5419c3c158bf3d97289abbb559 else 0))))) else (if j < 716 then (if j < 713 then (if j < 687 then (if j = 686 then 0x422f7f9cb64f9b4c456cffd981ad93b7987 else 0) else (if j = 687 then 0x41b0effcce455abc5569f39a01d9a4c6558 else 0)) else (if j < 714 then (if j = 713 then 0x4f2e1fa0c7439d3bb590ffda0235b8a597d else 0) else (if j < 715 then (if j = 714 then 0x58ac3ffcc038211b0999ed9b9309c3a157c else 0) else (if j = 715 then 0x486f7fc8dc379c0c6188ffdae1a9bfb3554 else 0)))) else (if j < 718 then (if j < 717 then (if j = 716 then 0x4aee6ffcb23e5d9bf18ef95a322daeb316a else 0) else (if j = 717 then 0x466ddfb8b9445d8c1d76ffdb819d9fadd84 else 0)) else (if j < 719 then (if j = 718 then 0x4e6d6ffcdc2d9ecbed93f85c2229baa9969 else 0) else (if j < 723 then (if j = 719 then 0x48ad4dcce9541b1c718fffdcb14dc6a9172 else 0) else (if j = 723 then 0x4a2ccfb0dd341fcc256fffdd1195aca617e else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 404 then (if j < 325 then (if j < 226 then (if j < 217 then (if j < 210 then (if j < 194 then (if j = 193 then 0x803f6302ee94983a71deffdb3269dd4de9a else 0) else (if j < 208 then (if j = 194 then 0x803ff4a3097f58cb317afc5b325dd44eab0 else 0) else (if j = 208 then 0x80001b6a0a552275963dbcac4212134f274 else 0))) else (if j < 212 then (if j = 210 then 0x80001c0a21639ea54e12c4ed91a5ff4e272 else 0) else (if j < 215 then (if j = 212 then 0x80001c51fd5b6165b201c62cb1c20b4ca6e else 0) else (if j = 215 then 0x8000183e5c49e5fa4581a1a973724697167 else 0)))) else (if j < 223 then (if j < 220 then (if j = 217 then 0x80001816253d685afda19faa83365797d5b else 0) else (if j < 222 then (if j = 220 then 0x8000185a9948a6e9b156a7a9433a4894168 else 0) else (if j = 222 then 0x800017a68f2aec0b0160ad6bc2226795150 else 0))) else (if j < 224 then (if j = 223 then 0x8000187a742728cb2580a92b22a2579a545 else 0) else (if j < 225 then (if j = 224 then 0x8000186e4e4023ca99b8a02973b2439895a else 0) else (if j = 225 then 0x800017d24838673ac9c1a12833ce589615a else 0))))) else (if j < 317 then (if j < 241 then (if j < 228 then (if j = 226 then 0x8000180ebc35682a5158aee9c2b24f96556 else 0) else (if j < 238 then (if j = 228 then 0x8000183a6d3c27da298fa429d356569415c else 0) else (if j = 238 then 0x80001a0f3b7553c5d9bc5fb2f9dd5a9a519 else 0))) else (if j < 314 then (if j = 241 then 0x800017dac5535d7895f871b038f17c9951f else 0) else (if j < 316 then (if j = 314 then 0x800015da9182333948673431f965e79b565 else 0) else (if j = 316 then 0x8000169a42853406552537b17939f097974 else 0)))) else (if j < 321 then (if j < 318 then (if j = 317 then 0x8000162e448cf046116d3732d931d69817c else 0) else (if j < 320 then (if j = 318 then 0x8000153a7c8b6c0954f034f32949c99bd73 else 0) else (if j = 320 then 0x8000161649876e1511e83673c901db96d7c else 0))) else (if j < 323 then (if j < 322 then (if j = 321 then 0x800016be1688f0042e053732c8fde894589 else 0) else (if j = 322 then 0x8000162a1892ab03ee633573a921ca95d91 else 0)) else (if j < 324 then (if j = 323 then 0x800016e6218a2a55b1e53ab228e1d896193 else 0) else (if j = 324 then 0x8000158e289425f5aa5736b3b925ba98d8d else 0)))))) else (if j < 346 then (if j < 339 then (if j < 328 then (if j < 326 then (if j = 325 then 0x8000168a388ca2d4969e3673f8d5ca96599 else 0) else (if j < 327 then (if j = 326 then 0x800016a61b9226830ec432f428f1ce93da6 else 0) else (if j = 327 then 0x800015c5ff9aa08463033333d931ae971ab else 0))) else (if j < 331 then (if j = 328 then 0x8000164222965c65babf35b3290db6985a6 else 0) else (if j < 337 then (if j = 331 then 0x800016de078f9fc4b2d9377318c1c2955b5 else 0) else (if j = 337 then 0x80001831e2873105cd70466999ae31725f0 else 0)))) else (if j < 343 then (if j < 340 then (if j = 339 then 0x80349a7abb4ed198be17e3ee4005a36923e else 0) else (if j < 342 then (if j = 340 then 0x8034daeb004f0f08e1d4e86dc005a764e3f else 0) else (if j = 342 then 0x80370a8ac12cd489ba24e9aed0057d67a47 else 0))) else (if j < 344 then (if j = 343 then 0x8035f9e2f84610192e1eec6d60059867639 else 0) else (if j < 345 then (if j = 344 then 0x80351b1ea747106995fde2ef30059f65643 else 0) else (if j = 345 then 0x80351abf014c0e4975cfeaedd005a363240 else 0))))) else (if j < 369 then (if j < 364 then (if j < 361 then (if j = 346 then 0x80369ac6d13fce497e2de7ae90059b6663a else 0) else (if j < 362 then (if j = 361 then 0x80001831478edc8922617724b39a628e659 else 0) else (if j = 362 then 0x800016c5339b6348fe3b8223a31e6d8ae5e else 0))) else (if j < 365 then (if j = 364 then 0x800017f8fd9b22582a6b86a442ba6d8726b else 0) else (if j < 367 then (if j = 365 then 0x800016e5599162d866638023236a6889666 else 0) else (if j = 367 then 0x800017fd2b8da2b87a57822443026f8a25c else 0)))) else (if j < 377 then (if j < 370 then (if j = 369 then 0x800017d4f38c2218ce957d23f312688ce6f else 0) else (if j < 371 then (if j = 370 then 0x800017f8839da62812a78b63b23e7286a7f else 0) else (if j = 371 then 0x80001640bea6a898866f8c22c2727587276 else 0))) else (if j < 397 then (if j < 378 then (if j = 377 then 0x8000178d0995670782718c2232c27785271 else 0) else (if j = 378 then 0x800015e11b94a668f279815e13f6708be7c else 0)) else (if j < 403 then (if j = 397 then 0x8037983db03b5b1ffda348983af9aee3167 else 0) else (if j = 403 then 0x803ff73da743a8bf98f74a36e3d566f5142 else 0))))))) else (if j < 532 then (if j < 490 then (if j < 416 then (if j < 410 then (if j < 405 then (if j = 404 then 0x803ff7b9bc45280f9cc64c37c3616ef0156 else 0) else (if j < 409 then (if j = 405 then 0x803f4791b151dfaffd1b517673197df2d4c else 0) else (if j = 409 then 0x803f487d894562affd094fb6c35d78ef151 else 0))) else (if j < 412 then (if j = 410 then 0x803f08c1a046624ffce35176d32581e9566 else 0) else (if j < 414 then (if j = 412 then 0x803dd8497c581a1ffd685774f3298aee54d else 0) else (if j = 414 then 0x803ef7dd645e615ffd0b4ef5639572f2554 else 0)))) else (if j < 487 then (if j < 417 then (if j = 416 then 0x800015da21951ef3b338317528f1b5961ab else 0) else (if j < 419 then (if j = 417 then 0x80001582389dd6e4bf542ef4e935a6999a7 else 0) else (if j = 419 then 0x80001585f99a1886572035726949a299db1 else 0))) else (if j < 488 then (if j = 487 then 0x8000158a2ee851d769de62a18c654d7162f else 0) else (if j < 489 then (if j = 488 then 0x800015e65ccb151715ed6762fb696072630 else 0) else (if j = 489 then 0x8000169e11c4d41825ee6462eb356776a31 else 0))))) else (if j < 499 then (if j < 494 then (if j < 491 then (if j = 490 then 0x8000154218d2d51869e766232b4d597622f else 0) else (if j < 493 then (if j = 491 then 0x800015fa33bbd98769f167e31b0d6276e30 else 0) else (if j = 493 then 0x800015ea2eb05618562268648a356f78239 else 0))) else (if j < 495 then (if j = 494 then 0x800015be0bc0d767822e66a31b015f75e3d else 0) else (if j < 496 then (if j = 495 then 0x800014a639ce58073a196822fb595273e38 else 0) else (if j = 496 then 0x800014ee2bd653378e2f67631b515671a3f else 0)))) else (if j < 528 then (if j < 510 then (if j = 499 then 0x80001555dfc3d518e63766a3baa1617863e else 0) else (if j < 527 then (if j = 510 then 0x803ff68dbc7111da6b2d1673b78da67e6f4 else 0) else (if j = 527 then 0x8000133b84942368e8f76efea4725d63551 else 0))) else (if j < 530 then (if j < 529 then (if j = 528 then 0x8000234b8591e3c8a1076e7ff43a646194b else 0) else (if j = 529 then 0x80010353969b25981cd06fbff446695d550 else 0)) else (if j < 531 then (if j = 530 then 0x80001283669ae5582535707e3492636154b else 0) else (if j = 531 then 0x8000137fe37fe09988d9949da8be8071d56 else 0)))))) else (if j < 743 then (if j < 605 then (if j < 601 then (if j < 533 then (if j = 532 then 0x800014074a8563e8e12d921dc896787396a else 0) else (if j < 599 then (if j = 533 then 0x8000132f797d6269b5398d9eb8b27977156 else 0) else (if j = 599 then 0x8000144b6396618885026ebf14565b62d57 else 0))) else (if j < 602 then (if j = 601 then 0x800014971e956507fd1e6efcf49e616395e else 0) else (if j < 604 then (if j = 602 then 0x80001397629ca1e7e138703fb44e5d60d4f else 0) else (if j = 604 then 0x8000159ef699a1c78945707c84a25764167 else 0)))) else (if j < 712 then (if j < 606 then (if j = 605 then 0x800013cf32a0a667093270be248a665e956 else 0) else (if j < 671 then (if j = 606 then 0x800014a713a224a72d2a703d44b25d60560 else 0) else (if j = 671 then 0x803ffb5693506eb251d4e647fb85b152a04 else 0))) else (if j < 741 then (if j = 712 then 0x8000149148cd1e7b4dac77301611b6a7d56 else 0) else (if j < 742 then (if j = 741 then 0x803c67d55cb53b12e97000657bb7348f54f else 0) else (if j = 742 then 0x803d780923a6fb432dc000664b5f5e8a93f else 0))))) else (if j < 760 then (if j < 754 then (if j < 744 then (if j = 743 then 0x803ac84d70b47983f91700662bbb1e8dd60 else 0) else (if j < 753 then (if j = 744 then 0x803b98a142a9ba41a1e100646beb369054c else 0) else (if j = 753 then 0x803e66d1beb4fc26207400682b234c88153 else 0))) else (if j < 756 then (if j = 754 then 0x803f94e1fab37be660af00686b1f6388938 else 0) else (if j < 758 then (if j = 756 then 0x803ff55ddca4fca5791400684aff8487125 else 0) else (if j = 758 then 0x803b37c159ad38c2f1bb00655be3338fd45 else 0)))) else (if j < 770 then (if j < 761 then (if j = 760 then 0x803ff5c5e8a1fc77d06b0669da577c80941 else 0) else (if j < 768 then (if j = 761 then 0x803e263a13b1fb37042800687b374387d53 else 0) else (if j = 768 then 0x800015adefac5b1b5978712eb68da7ac561 else 0))) else (if j < 773 then (if j < 771 then (if j = 770 then 0x80001631adb5581b31ae712f2671a7ac55f else 0) else (if j = 771 then 0x8000149dcfb51c4b25b272aef679afa9162 else 0)) else (if j < 774 then (if j = 773 then 0x800015663ba6566bed7f6defb68d95b195b else 0) else (if j = 774 then 0x80001431feba58ec397b6ff0567198b0d53 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 177 oHint uHint (177+k)) 592 14 := by
  decide +kernel


theorem checked : Rows 177 178 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row177

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
