import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row068

private def oHint (j : Nat) : Nat := (if j < 490 then (if j < 212 then (if j < 209 then (if j < 207 then (if j = 102 then 0x40542761e7ffc032579cb5d9f3a2b219b9a else 0) else (if j < 208 then (if j = 207 then 0x6a49b43753890019ab1b6e76107de54dba9 else 0) else (if j = 208 then 0x668914af57824139531a66b7d005ca54fc9 else 0))) else (if j < 210 then (if j = 209 then 0x71cab3df5192c019631b783550ee024876a else 0) else (if j < 211 then (if j = 210 then 0x6ec8b4136a8b4018f3306e38b029e64b79d else 0) else (if j = 211 then 0x718683ef4c864019bf3c6a78c045f040fc4 else 0)))) else (if j < 292 then (if j < 213 then (if j = 212 then 0x72c5f3e363838179074b5efbe005cf497cf else 0) else (if j < 214 then (if j = 213 then 0x7a88c3eb54904018d742747820be0e41369 else 0) else (if j = 214 then 0x8007348b42820018c36e5db9b111fe40fa6 else 0))) else (if j < 488 then (if j < 487 then (if j = 292 then 0x8b40b2d7847f81f90f715f3ff09e1d197d8 else 0) else (if j = 487 then 0xb99e784d6cffe505c0d3351a697b3a64a59 else 0)) else (if j < 489 then (if j = 488 then 0xb81e582179ffe475e0d13719498b3f6a244 else 0) else (if j = 489 then 0xba1ff82567ffe465d4e5321b09373f64669 else 0))))) else (if j < 497 then (if j < 493 then (if j < 491 then (if j = 490 then 0xbb9f982547ffe7b630b93459d9974562a5c else 0) else (if j < 492 then (if j = 491 then 0xb95fc7796cffe5c628df37d9993b5464e51 else 0) else (if j = 492 then 0xb9dff7cd68ffe365bd113459d93b506a249 else 0))) else (if j < 495 then (if j < 494 then (if j = 493 then 0xbca0981947ffe645e0e83059c9834d66e58 else 0) else (if j = 494 then 0xbce077b545ffe5c5e10c331a294b5b63a54 else 0)) else (if j < 496 then (if j = 495 then 0xbbdf57a549ffe75624e23718f9a35964a40 else 0) else (if j = 496 then 0xbe5f38413affe685bcf231d979d34d66646 else 0)))) else (if j < 500 then (if j < 498 then (if j = 497 then 0xbb1f879150ffe64628ef3798399f5c6a231 else 0) else (if j < 499 then (if j = 498 then 0xbc61f78d2cffe7d640f3335a69275a5fa6a else 0) else (if j = 499 then 0xbf2147f914ffe83604fa301a79735660265 else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0xbd21271132ffe8165d033758e9537261e46 else 0) else (if j = 501 then 0xbe6127811dffe98660e33458c99b656264d else 0)) else (if j < 510 then (if j = 502 then 0xbf2147ad17ffe716091d3219397b6866e42 else 0) else (if j = 510 then 0xd1e5930aa0203ffc8cfc182d613bc1d2175 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 511 then (if j < 283 then (if j < 246 then (if j < 167 then (if j < 165 then (if j < 149 then (if j = 145 then 0x80361de5e27998645632ffe00506124c57c else 0) else (if j = 149 then 0x80369d9a0d871734d5d4ffdf94f21c49588 else 0)) else (if j < 166 then (if j = 165 then 0x80001934cf77a278e2a9736465225c82e40 else 0) else (if j = 166 then 0x800017617063a4a942926b64058a5f87237 else 0))) else (if j < 191 then (if j < 168 then (if j = 167 then 0x80001589a47564da32506c6375be618ce19 else 0) else (if j = 168 then 0x800014462f5926da4a5f66a325fa698fe0f else 0)) else (if j < 242 then (if j = 191 then 0x8036b5cd4a59628ffdb85f17789996e6db8 else 0) else (if j < 244 then (if j = 242 then 0x80001b44707ae22786d07724c4e65f7c650 else 0) else (if j = 244 then 0x80001759407a6488ee816f6405866084a32 else 0))))) else (if j < 256 then (if j < 252 then (if j < 250 then (if j = 246 then 0x8000165e0c4fa5f94a7067e3a5f65e8a222 else 0) else (if j = 250 then 0x800016c1bf5ca5d9be5568a3b5ca608be22 else 0)) else (if j < 254 then (if j = 252 then 0x800018dcc278a5893a807024453a6484e39 else 0) else (if j < 255 then (if j = 254 then 0x80001ab84771e538aac87264a4e26b8024c else 0) else (if j = 255 then 0x80001988dd6626090a876d6465526484e3b else 0)))) else (if j < 263 then (if j < 258 then (if j = 256 then 0x80001d502368a1773f00786524b2627a257 else 0) else (if j = 258 then 0x80001b905e5da5b87ecf6f64b4fe6b8024d else 0)) else (if j < 278 then (if j = 263 then 0x80001d24824ba4c776da7124f4fe647d253 else 0) else (if j < 279 then (if j = 278 then 0x800016de3e8892bb69e59024e8759e8b982 else 0) else (if j = 279 then 0x8000173a379414fa7dbd8d2548d99988980 else 0)))))) else (if j < 323 then (if j < 311 then (if j < 291 then (if j < 284 then (if j = 283 then 0x80001842667e91aaf5bb8ea5c89d7e8cd8c else 0) else (if j = 284 then 0x8000178224901b59bd988e6518d5998658c else 0)) else (if j < 310 then (if j = 291 then 0x800018963283962aa5928f2518b17a8d195 else 0) else (if j = 310 then 0x8000179e717f926c0d83922658598088595 else 0))) else (if j < 320 then (if j < 312 then (if j = 311 then 0x8000195a817e880e651c8966c7d97a98198 else 0) else (if j = 312 then 0x8000176a4090558b99698f65c8918a88592 else 0)) else (if j < 321 then (if j = 320 then 0x803e43aa4e86165ffd43c314d852b23adf1 else 0) else (if j < 322 then (if j = 321 then 0x803ff4ede6911bbd7577c455f892a836de5 else 0) else (if j = 322 then 0x803ff3c5e29cd8de9d79c7554856b7391da else 0))))) else (if j < 397 then (if j < 326 then (if j < 325 then (if j = 323 then 0x803d35322898544ffcdec05687dec639dee else 0) else (if j = 325 then 0x803ff45a5d8ed14f6d58c054287ad63a5db else 0)) else (if j < 327 then (if j = 326 then 0x803ff535e09d981c09ccc1d578a2be3d1c4 else 0) else (if j < 331 then (if j = 327 then 0x803ff3b9c2aa96ce2da2c3d5886ac93c1bf else 0) else (if j = 331 then 0x803ff57df2a5d37d996dbe16086edf39dc2 else 0)))) else (if j < 417 then (if j < 416 then (if j = 397 then 0x803ff396357d5b19a2d5e0df47e642654b9 else 0) else (if j = 416 then 0x803ff3a20e9b16ecd5f1bd94b926c13f9b2 else 0)) else (if j < 419 then (if j = 417 then 0x803ff342449dcf8f25a8c053b896db3f5c1 else 0) else (if j < 421 then (if j = 419 then 0x803f730a06a8d33ffd58bd15b882d73c1c2 else 0) else (if j = 421 then 0x803ff4b225abc8fc8646b215786ef3485ad else 0))))))) else (if j < 680 then (if j < 536 then (if j < 515 then (if j < 513 then (if j < 512 then (if j = 511 then 0x803ff793a55be431427664fe7431b255678 else 0) else (if j = 512 then 0x803ff57bee59b034d519757f23f1bb4f24e else 0)) else (if j < 514 then (if j = 513 then 0x803ff9275d57920017d658bd2439ba58ea3 else 0) else (if j = 514 then 0x8039c94b1b690d506fff5af634c5cd6529e else 0))) else (if j < 517 then (if j < 516 then (if j = 515 then 0x8039395b1559dd20075c5f75f515c564e8b else 0) else (if j = 516 then 0x803ff81f8243e970e29c653d6449b755280 else 0)) else (if j < 518 then (if j = 517 then 0x803cf8e74552672006c9617aa47db75b694 else 0) else (if j < 519 then (if j = 518 then 0x803fc79fa65e2f20060d697d8405b25767b else 0) else (if j = 519 then 0x803839b70b5e14b007c55a33d515cf692a3 else 0))))) else (if j < 631 then (if j < 597 then (if j < 596 then (if j = 536 then 0x803ff23f5ac3e01585a631295c95a063a50 else 0) else (if j = 596 then 0x803a28a72c685b70075360f8049dc06228f else 0)) else (if j < 598 then (if j = 597 then 0x803d18274a5b6360070a643a8435bc5d68f else 0) else (if j < 630 then (if j = 598 then 0x803bf9870b5811f057ff58b78485cd62aaf else 0) else (if j = 630 then 0x800019126c43e2145b0c9b28f3ba4a4f291 else 0)))) else (if j < 634 then (if j < 632 then (if j = 631 then 0x80001a06712ae5d56ead9f28f3ce5149e88 else 0) else (if j = 632 then 0x800017265758da4772f897a7a412355928d else 0)) else (if j < 635 then (if j = 634 then 0x80001bc68b3fdd158a54d5e3248e2248a10 else 0) else (if j < 677 then (if j = 635 then 0x80001bca5e405f559e57d1a254963149e18 else 0) else (if j = 677 then 0x80001a32d43b1846fe7459226c2d2b82e34 else 0)))))) else (if j < 700 then (if j < 694 then (if j < 689 then (if j < 688 then (if j = 680 then 0x80001bf6992c9a368a785c229c1d317f230 else 0) else (if j = 688 then 0x80001d7e47411ef4a245dda2a42e3745608 else 0)) else (if j < 691 then (if j = 689 then 0x80001bce6b461d05fe3dd3a2f4a22b4960c else 0) else (if j < 693 then (if j = 691 then 0x80001b128649dbf5b665d123149a234aa18 else 0) else (if j = 693 then 0x80001cfe2f3fddf5a650d922746a384620b else 0)))) else (if j < 697 then (if j < 696 then (if j = 694 then 0x80001dd60e455fb47e54db624422434620b else 0) else (if j = 696 then 0x80001bfa4e4c5d852a64d3a2a4663149618 else 0)) else (if j < 698 then (if j = 697 then 0x80001c8e5839db95f26dd762d46a2b47214 else 0) else (if j < 699 then (if j = 698 then 0x80001f31ff2f5dd4ce70e662540a3b3f606 else 0) else (if j = 699 then 0x80001d81ec441e054a75d7a2145a3c45e17 else 0))))) else (if j < 706 then (if j < 702 then (if j < 701 then (if j = 700 then 0x80001fa1c9351f047675e6a253de4c3ee01 else 0) else (if j = 701 then 0x80029ffd7c44a0a3f273db21842a4d46e08 else 0)) else (if j < 704 then (if j = 702 then 0x80001d9a034c1cb4867edb22941e3d45214 else 0) else (if j < 705 then (if j = 704 then 0x80001f85ae42df93ce7ee2e243ce5341204 else 0) else (if j = 705 then 0x8000dffd853b9d14969de2a23402484020a else 0)))) else (if j < 745 then (if j < 710 then (if j = 706 then 0x800b6ffd404ae0b4427fca6134ee44519fb else 0) else (if j = 710 then 0x803ff85931a363583de134a6cb5dee5aa94 else 0)) else (if j < 747 then (if j = 745 then 0x80033ffd2d4bdf0456a2d7a1b442514660a else 0) else (if j < 748 then (if j = 747 then 0x800e8ffd084e2034ea86bee0d55a4157a01 else 0) else (if j = 748 then 0x800e6ffd064ce1f46690c0a0e5324b56dfb else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 68 oHint uHint (68+k)) 704 11 := by
  decide +kernel


theorem checked : Rows 68 69 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row068

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
