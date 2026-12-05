import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row014

private def oHint (j : Nat) : Nat := (if j < 479 then (if j < 224 then (if j < 218 then (if j < 215 then (if j < 40 then (if j = 36 then 0x4b6eb18701c44b9f90df277ff14fab75970 else 0) else (if j < 41 then (if j = 40 then 0x502ff182ecb8cb8ffd092b7df14fab74988 else 0) else (if j = 41 then 0x4ab0028b09bec3df613423fff14bb177972 else 0))) else (if j < 216 then (if j = 215 then 0x462ac44fff7fda536e684fec0325dc79372 else 0) else (if j < 217 then (if j = 216 then 0x466ac393ff779d13a27f52ea1349c27b38e else 0) else (if j = 217 then 0x43eaf35fff725ce3d2994debf329c878b8e else 0)))) else (if j < 221 then (if j < 219 then (if j = 218 then 0x46e9a42fff731d135a7c4d2a937dd379785 else 0) else (if j < 220 then (if j = 219 then 0x48a934efff811a62f65653a9f359da7e365 else 0) else (if j = 220 then 0x4529b4c7ff8699a286734d6cf32de27c75a else 0))) else (if j < 222 then (if j = 221 then 0x432a1367ff7b1cc31aa452ebc33db37db7b else 0) else (if j < 223 then (if j = 222 then 0x3f2a8313ff74dce346c64c6e230db77ab82 else 0) else (if j = 223 then 0x402b2393ff739c639a9c482e8339cc71791 else 0))))) else (if j < 399 then (if j < 227 then (if j < 225 then (if j = 224 then 0x43ea7427ff759bd3a2754dac1361cd73f8f else 0) else (if j < 226 then (if j = 225 then 0x3f6a62d7ff6a9f43a6c04cab7355a7787b2 else 0) else (if j = 226 then 0x412ab417ff7f9ab3068a4bee333dcc76376 else 0))) else (if j < 228 then (if j = 227 then 0x44698513ff841892ea60502c0359d77a766 else 0) else (if j < 398 then (if j = 228 then 0x432903f7ff77dd02baa14c2c436dc67b777 else 0) else (if j = 398 then 0x67bf5fa8f2375b8ffc99f11025102ff8de1 else 0)))) else (if j < 402 then (if j < 400 then (if j = 399 then 0x69be0ffd421e5fdf3c83eb4f363422f45de else 0) else (if j < 401 then (if j = 400 then 0x607c1fa1610da2ef4c8be013766401ea603 else 0) else (if j = 401 then 0x637afffd701063ee847bdd51569038ef9d8 else 0))) else (if j < 477 then (if j = 402 then 0x613effe0f033ddcf649ce70fb5a01fffde1 else 0) else (if j < 478 then (if j = 477 then 0x653e5ffd02275ddfdc98f31194c84ff85b4 else 0) else (if j = 478 then 0x61befffd0b1bdf8fcca6ef9225501ef79cd else 0)))))) else (if j < 764 then (if j < 485 then (if j < 482 then (if j < 480 then (if j = 479 then 0x60fcdfa0e8421d4f0c9ae390950067ffdc0 else 0) else (if j < 481 then (if j = 480 then 0x5bfd2ffd0025e19fd06be312c53c25fa9e4 else 0) else (if j = 481 then 0x5efeef6ccd36db7ffccff1d3843450fa1b9 else 0))) else (if j < 483 then (if j = 482 then 0x57fd4fc4d0265f5ffcbfeb95d4344af91b5 else 0) else (if j < 484 then (if j = 483 then 0x5dfbdffd2d1a226e7cb0df9225f447f81b8 else 0) else (if j = 484 then 0x5b3c1ffcf12c5f5f0cb2e51314d46bfd9a0 else 0)))) else (if j < 712 then (if j < 486 then (if j = 485 then 0x57bd3f68be3c1ebf5cc0e193d49c4effdc4 else 0) else (if j < 711 then (if j = 486 then 0x5a7daf90c53ddb0f7cd9edd3b3f478ffd96 else 0) else (if j = 711 then 0xabbacb95e050fff1558dc67b083a540bcb8 else 0))) else (if j < 762 then (if j = 712 then 0xb7bb0c1dd245bff22d6fd7b56922260bcc3 else 0) else (if j < 763 then (if j = 762 then 0xbd5bd5f5f5ec2a02d18a6b14effdd23566d else 0) else (if j = 763 then 0x9dbac91a10693f81d987a9bff78a81088e5 else 0))))) else (if j < 772 then (if j < 769 then (if j < 765 then (if j = 764 then 0x8ef6e8663669bb0249ba98fff6f27e1bd01 else 0) else (if j < 768 then (if j = 765 then 0x8d3767125c7879c2ed9d8f7ff7029219915 else 0) else (if j = 768 then 0xa3fa59620a61fff27968b3fc184e59070f7 else 0))) else (if j < 770 then (if j = 769 then 0x9d79eae204523f00edbbb5bff7826310cb6 else 0) else (if j < 771 then (if j = 770 then 0xa1fa7a5a11503ff1b997bafdb836400b4d0 else 0) else (if j = 771 then 0xaafcfb61f5537ff1956cc4fa592637080bb else 0)))) else (if j < 775 then (if j < 773 then (if j = 772 then 0x9afb58d21f6c3eb22579a4fff8467506cdb else 0) else (if j < 774 then (if j = 773 then 0x99bad87641617ff2856da77f985e52044fd else 0) else (if j = 774 then 0xa9fb8a061453bff2d954be39095627060f5 else 0))) else (if j < 776 then (if j = 775 then 0xa23d0b02005ffff09588bbbdf832570a8b7 else 0) else (if j < 777 then (if j = 776 then 0x8fb8685248683c9225a2a0bff78a58148ff else 0) else (if j = 777 then 0x8937665e8a797a232d83907ff7127a16930 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 513 then (if j < 361 then (if j < 297 then (if j < 284 then (if j < 81 then (if j < 80 then (if j = 79 then 0x80001881df7922a7f9f96fa846c21886dd9 else 0) else (if j = 80 then 0x80001701c879a4683a416ea5c6c62588df0 else 0)) else (if j < 282 then (if j = 81 then 0x800018862864df57c24276e8565207889e1 else 0) else (if j = 282 then 0x803ff4ad93822cadd8fa559ddac0eacc60b else 0))) else (if j < 294 then (if j < 285 then (if j = 284 then 0x803ff419a78dafced06f5a9cba5ce6cfa19 else 0) else (if j = 285 then 0x803ff51d8592705db07b57db1ab4ddd7a0f else 0)) else (if j < 295 then (if j = 294 then 0x803ff4f22978441c9753513ac6a279910af else 0) else (if j < 296 then (if j = 295 then 0x803ff4a5d5794e0c7f1c50ba673e5d8b8c2 else 0) else (if j = 296 then 0x803ff43e257710bb2719563ae6fe5b8b4b6 else 0))))) else (if j < 311 then (if j < 303 then (if j < 301 then (if j = 297 then 0x803ff442128d4adbcf0753bb26ba77868c5 else 0) else (if j = 301 then 0x803ff355f77f87fcb38a58b966ee6f8e4aa else 0)) else (if j < 304 then (if j = 303 then 0x803ff5020e67463ca7885578072672924ac else 0) else (if j = 304 then 0x803ff5223d76874b774f57f896de848acb6 else 0))) else (if j < 334 then (if j < 332 then (if j = 311 then 0x803b66b60c72e29ffc5455dc79a54bb9e51 else 0) else (if j = 332 then 0x803ff569fb7982dcff5952b8170e878b8c2 else 0)) else (if j < 337 then (if j = 334 then 0x803ff3edc782475cd38d5a77175e7c880b9 else 0) else (if j < 342 then (if j = 337 then 0x803ff496068d41bc836758b626e69d880cc else 0) else (if j = 342 then 0x800018c5c65c6468164c729de805d88c64f else 0)))))) else (if j < 371 then (if j < 365 then (if j < 363 then (if j < 362 then (if j = 361 then 0x800019d2345f60e67e325ca815be7a75e49 else 0) else (if j = 362 then 0x800018ba2e6be5266a0c5ea865b67d7523e else 0)) else (if j < 364 then (if j = 363 then 0x8000170e6d62e6473e135b2815de7079247 else 0) else (if j = 364 then 0x800019c21b6be4c566276068a56e8c71e43 else 0))) else (if j < 368 then (if j < 367 then (if j = 365 then 0x800018de535d25a5aa435ae8b5768874652 else 0) else (if j = 367 then 0x800019de345a6545ca2c5b6895829573a44 else 0)) else (if j < 369 then (if j = 368 then 0x800017de4859a42752485ba705f2697a255 else 0) else (if j < 370 then (if j = 369 then 0x8000196a2454e4264a5e5ce755a28276256 else 0) else (if j = 370 then 0x8000198df467a6457a4e62a7856a8d7264b else 0))))) else (if j < 420 then (if j < 377 then (if j < 376 then (if j = 371 then 0x800018620a6fe7860a2a61e7f5928174243 else 0) else (if j = 376 then 0x800018724a5ea846061f5b6825869474e46 else 0)) else (if j < 378 then (if j = 377 then 0x8000198a375ea844c63e5d28453aa371e4d else 0) else (if j = 378 then 0x800017ce4358a716a2525d2575aa8579261 else 0))) else (if j < 422 then (if j < 421 then (if j = 420 then 0x800019619eb7a0550debae23485a486611e else 0) else (if j = 421 then 0x800018d9f0ae1177a62cab2498165460934 else 0)) else (if j < 511 then (if j = 422 then 0x800019516d6624d812567b5d37e1d38da40 else 0) else (if j < 512 then (if j = 511 then 0x803ffdb1dd5c72a77c43f8a6f3e5937ad33 else 0) else (if j = 512 then 0x80356a222c6a2cbb6c01cba3554dbb83184 else 0))))))) else (if j < 596 then (if j < 578 then (if j < 517 then (if j < 515 then (if j < 514 then (if j = 513 then 0x803fff797d51e9f459aefd2913d9957351b else 0) else (if j = 514 then 0x803eeffd645da3125a63f8aa53bd9e71121 else 0)) else (if j < 516 then (if j = 515 then 0x803fff556d56ae1345b5f4e9f4018c7312e else 0) else (if j = 516 then 0x803ffdd5b2493586b8b6f3a8a4258d7812d else 0))) else (if j < 519 then (if j < 518 then (if j = 517 then 0x803ffe95705df4b564d5f1e904058c7613d else 0) else (if j = 518 then 0x803fed75ce673806f401efe7e3e58e7c947 else 0)) else (if j < 551 then (if j = 519 then 0x803fcffd4359e6521270f3eb63f1906ed2b else 0) else (if j < 577 then (if j = 551 then 0x800019da828852954a6aa260a8f94960e62 else 0) else (if j = 577 then 0x803acf899c47df44b645ffda05ddaa7c14b else 0))))) else (if j < 587 then (if j < 582 then (if j < 580 then (if j = 578 then 0x803b2fb9b355db332a8dffd9a589b680149 else 0) else (if j = 580 then 0x803b5fcd97481694cabdffda7591b87f93c else 0)) else (if j < 586 then (if j = 582 then 0x803bcf798554d6051aa5ffdb7561b47cd47 else 0) else (if j = 586 then 0x803b9c29ef616cfad801e965048da57c950 else 0))) else (if j < 590 then (if j < 588 then (if j = 587 then 0x8030f8d62385d74ffc1dc0a17591da85d9a else 0) else (if j = 588 then 0x8032e952377065ed5801c3a23599ca83d93 else 0)) else (if j < 591 then (if j = 590 then 0x803ffef95c60aef64ce9fba883b5927612c else 0) else (if j < 595 then (if j = 591 then 0x80393bd5e16a7159c001d9a534d1aa7e16e else 0) else (if j = 595 then 0x803ffffd1b5b676431fcfe6a43959571d1a else 0)))))) else (if j < 728 then (if j < 632 then (if j < 598 then (if j < 597 then (if j = 596 then 0x803fff5d7264ef33695cf969738d9475d2d else 0) else (if j = 597 then 0x803ffed5715733f44d31f66a53a19177524 else 0)) else (if j < 617 then (if j = 598 then 0x803ecffd254ea7431e6af4abe3ed976f518 else 0) else (if j = 617 then 0x803596b97055bff5d2185867357f88699a0 else 0))) else (if j < 710 then (if j < 653 then (if j = 632 then 0x803ff0b6139ea1177f57a999385a87960d1 else 0) else (if j = 653 then 0x803b8f6d705c0996befbffdc8505c17fd37 else 0)) else (if j < 721 then (if j = 710 then 0x8000188a0e5f18a9ca598fed24f60c8e16c else 0) else (if j < 727 then (if j = 721 then 0x80001d326b2563c8ad4e80b3551e1a8794f else 0) else (if j = 727 then 0x80001cfe761fe4f8e1457d32c4f6328a14f else 0))))) else (if j < 736 then (if j < 730 then (if j < 729 then (if j = 728 then 0x80001c06533a22391d5b80b2551a1b89554 else 0) else (if j = 729 then 0x80001b06413fe1d9a17a7f30d532248c956 else 0)) else (if j < 731 then (if j = 730 then 0x80056f0ea5006647c5457e32855e238555a else 0) else (if j = 731 then 0x80081e5a860065788d6b7c30458a2988d66 else 0))) else (if j < 739 then (if j < 738 then (if j = 736 then 0x80001e5e880be51869487cb474fa2e88143 else 0) else (if j = 738 then 0x8000198a6249a2aa21627c7014fe388fd57 else 0)) else (if j < 740 then (if j = 739 then 0x80001bbe753564b9811b7c72c4aa388d551 else 0) else (if j < 746 then (if j = 740 then 0x80001b5e8333a4a975307a3264c6418c551 else 0) else (if j = 746 then 0x80035cb801dad7d76a0f94556b7d4b8e5fb else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 14 oHint uHint (14+k)) 768 1 := by
  decide +kernel


theorem checked : Rows 14 15 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row014

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
