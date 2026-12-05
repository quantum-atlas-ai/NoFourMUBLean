import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row181

private def oHint (j : Nat) : Nat := (if j < 674 then (if j < 444 then (if j < 428 then (if j < 425 then (if j < 424 then (if j = 423 then 0xc350e86bff65ee614d1262eae7138946d5a else 0) else (if j = 424 then 0xc2d127ebff656e712d3a64abd6c79a4594a else 0)) else (if j < 426 then (if j = 425 then 0xc452e853ff602d2201145d28d7a3964416d else 0) else (if j < 427 then (if j = 426 then 0xc513782bff59ef4211145fada6cf8445957 else 0) else (if j = 427 then 0xc5540857ff5d6fe189135aab870b8e4d156 else 0)))) else (if j < 430 then (if j < 429 then (if j = 428 then 0xc6d25833ff6330c0a130632db6938e4c532 else 0) else (if j = 429 then 0xc41447e3ff58ade26d285eec670f8d42d60 else 0)) else (if j < 431 then (if j = 430 then 0xc494d81bff5aee91f12659ea8747994995e else 0) else (if j < 443 then (if j = 431 then 0xc45477dbff5b304181375eadc67b954c542 else 0) else (if j = 443 then 0xc7d98ffe106227a58080736018839b86c64 else 0))))) else (if j < 457 then (if j < 446 then (if j < 445 then (if j = 444 then 0xc4d8cffe3163e785047574e1b80f828607f else 0) else (if j = 445 then 0xc6195ffe2661e5b4f4aa77a0f8637d89064 else 0)) else (if j < 447 then (if j = 446 then 0xc4d8bffe1f5e6745149e802107df8681875 else 0) else (if j < 456 then (if j = 447 then 0xc79a8ffe285de775907471a118878985c71 else 0) else (if j = 456 then 0xc6da5ffe3a59e5c510ad7b61983b7384c6f else 0)))) else (if j < 506 then (if j < 503 then (if j = 457 then 0xc71b4ffe265b6704c4ba75a0187b828906f else 0) else (if j < 504 then (if j = 503 then 0xc619bffdef5be795b0b07d1f586b9583462 else 0) else (if j = 504 then 0xc6da7ffe11586735a4a27c60785f888186b else 0))) else (if j < 672 then (if j = 506 then 0xc91c0ffdfe5ae72558c0755e78e7968905a else 0) else (if j < 673 then (if j = 672 then 0x47b5affcc84496fd6969fe9133418ed2546 else 0) else (if j = 673 then 0x4e312e30e15857ecd589ffd3033d93b718d else 0)))))) else (if j < 685 then (if j < 679 then (if j < 676 then (if j < 675 then (if j = 674 then 0x47b33eb90251565d196bffd202e9a1c2976 else 0) else (if j = 675 then 0x43b33f84b55117cd296affd302cd75ca978 else 0)) else (if j < 677 then (if j = 676 then 0x46347ffce13e17dd316afa5442b9a8cfd37 else 0) else (if j < 678 then (if j = 677 then 0x4d716e9cff49583cd588ffd492d9b5b7968 else 0) else (if j = 678 then 0x512f9eacb7539a8c7198ffd622e59faed85 else 0)))) else (if j < 682 then (if j < 680 then (if j = 679 then 0x4a719f90ad4759fcdd87ffd592b593bed65 else 0) else (if j < 681 then (if j = 680 then 0x4fefbf00e7409a7c8999ffd74299baafd67 else 0) else (if j = 681 then 0x4aaf7e44f053192ca184ffd64281a2b1d8d else 0))) else (if j < 683 then (if j = 682 then 0x4032bfc4c947985d2165ffd572298acad64 else 0) else (if j < 684 then (if j = 683 then 0x46716ea11148d80d016fffd60231b6bcd67 else 0) else (if j = 684 then 0x526efffc9d3c9d7c319cfd58f295afad969 else 0))))) else (if j < 715 then (if j < 687 then (if j < 686 then (if j = 685 then 0x46f11fa4ce3cda3cf183ffd7a229a3bf555 else 0) else (if j = 686 then 0x436f0e90e95059dccd6fffd871d196b718d else 0)) else (if j < 713 then (if j = 687 then 0x3d722f98e94058bd4d5bffd83179a1ca94f else 0) else (if j < 714 then (if j = 713 then 0x4eedbeb8eb45dbbc4192ffd91241b4a7d84 else 0) else (if j = 714 then 0x53ad3ffcbd33df8bdd92fa9a0289b5a7d76 else 0)))) else (if j < 718 then (if j < 716 then (if j = 715 then 0x48ef4ed5033a1aaced86ffda01c1bfb4d58 else 0) else (if j < 717 then (if j = 716 then 0x486ebf68cf3d5bcc9d8affd8f1fda7b616b else 0) else (if j = 717 then 0x472daec0df46dc1ca576ffdaa1b19faf987 else 0))) else (if j < 719 then (if j = 718 then 0x4b6e1f90e82d1d4cad8cffdb11d5b4aed62 else 0) else (if j < 723 then (if j = 719 then 0x492d7d3cf8569a2ced8bffdca139c7abd6d else 0) else (if j = 723 then 0x4a2cceecf0381e7ca96effdc718dabaa17c else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 414 then (if j < 327 then (if j < 238 then (if j < 220 then (if j < 215 then (if j < 193 then (if j = 190 then 0x803ff51f428c94397d9fdc9972aa0b646ab else 0) else (if j < 194 then (if j = 193 then 0x803ff32f1292d84a01d2e958d2c5f26229e else 0) else (if j = 194 then 0x803ff4d7277d992ab171e157f311ec65eb1 else 0))) else (if j < 217 then (if j < 216 then (if j = 215 then 0x80001886474a258a717f90a7348e4aa2d57 else 0) else (if j = 216 then 0x800017da0a53e4aa85c98aa6e4fe4ca0560 else 0)) else (if j < 218 then (if j = 217 then 0x8000186a113e27cb1d9d8ee7f46259a394c else 0) else (if j = 218 then 0x800018c1ed50643a65ca876605764ea1159 else 0)))) else (if j < 224 then (if j < 222 then (if j = 220 then 0x800018a28148e699e15495a734564ca0158 else 0) else (if j < 223 then (if j = 222 then 0x800018027b2b6b6b255b9aa9b35266a1541 else 0) else (if j = 223 then 0x800018d26227682b517b9768e3d257a6935 else 0))) else (if j < 226 then (if j < 225 then (if j = 224 then 0x800018b23d40233ac9b690a724c247a4149 else 0) else (if j = 225 then 0x8000181e3738e68aedbf94a714925a9dd4e else 0)) else (if j < 228 then (if j = 226 then 0x80001856a93527aa85559d6853b250a1947 else 0) else (if j = 228 then 0x80001886573ce76a518d93279472599f54c else 0))))) else (if j < 319 then (if j < 314 then (if j < 241 then (if j = 238 then 0x800019bf2579d42601c3682eaa45669a515 else 0) else (if j < 313 then (if j = 241 then 0x80001792ad571e08d9fa77ec096d879b916 else 0) else (if j = 313 then 0x8008f5dea27e2fcbc4014466ba99ff9c56e else 0))) else (if j < 317 then (if j < 316 then (if j = 314 then 0x800015ba9d81b499ec272f2b0b1df8a3949 else 0) else (if j = 316 then 0x8000168e468575b6c0ed322a3b0204a1155 else 0)) else (if j < 318 then (if j = 317 then 0x8000161e4b8d71d6753830ab8b09e7a1d5e else 0) else (if j = 318 then 0x8000150e888bad19ecb72dec1b21d9a5556 else 0)))) else (if j < 323 then (if j < 321 then (if j < 320 then (if j = 319 then 0x800015828c83eaa978fb2facaac9e0a355d else 0) else (if j = 320 then 0x800016064d876f8555c0306c8acdec9fd60 else 0)) else (if j < 322 then (if j = 321 then 0x800016c2148971a459dd30eb4ad1fb9e56b else 0) else (if j = 322 then 0x8000162a1893ac740a412eec3af9dc9f974 else 0))) else (if j < 325 then (if j < 324 then (if j = 323 then 0x800016e6258aabd5e9ba332b1ab5e89fd76 else 0) else (if j = 324 then 0x8000157e2c94a725de352fac8afdcba2570 else 0)) else (if j < 326 then (if j = 325 then 0x8000168a3b8d23e4a2852f2cfaa9d99f97e else 0) else (if j = 326 then 0x800016b21993a7a302ad2bacaad5de9dd8a else 0)))))) else (if j < 370 then (if j < 360 then (if j < 331 then (if j < 328 then (if j = 327 then 0x800015c5fe9c21845af02bec9b0dbfa0990 else 0) else (if j < 330 then (if j = 328 then 0x8000164225975d35c2a92dec4ae1c4a198b else 0) else (if j = 330 then 0x800014c2479c591916412d2c0b39b7a497b else 0))) else (if j < 345 then (if j < 340 then (if j = 331 then 0x800016ea0690e0c4a6c52f2c1aa1d19f19a else 0) else (if j = 340 then 0x80383b2b2a434c6901e8e22d30057b7a238 else 0)) else (if j < 346 then (if j = 345 then 0x80389af32e400b89a9e3e52d10057778639 else 0) else (if j = 346 then 0x803a4afaf5320bd9aa4ee12e20056e7c632 else 0)))) else (if j < 364 then (if j < 361 then (if j = 360 then 0x8000167dae8d5e6996315d5fc5ea539d64d else 0) else (if j < 362 then (if j = 361 then 0x800017dd518c5c0986665ba0e5924f9ee58 else 0) else (if j = 362 then 0x800016893c97e2895e4464dfb52a599d65b else 0))) else (if j < 367 then (if j < 365 then (if j = 364 then 0x800017ad099761b89e6f68a094ca569a267 else 0) else (if j = 365 then 0x800016a95f8e2228d668641f555a569b664 else 0)) else (if j < 369 then (if j = 367 then 0x800017b5328aa218e65e656074fe5b9c65a else 0) else (if j = 369 then 0x80001784fc88e1993a9a5fe0051a539f66e else 0))))) else (if j < 405 then (if j < 378 then (if j < 371 then (if j = 370 then 0x800017a89298e5888aaa6ba0145a599ae7b else 0) else (if j < 377 then (if j = 371 then 0x80001608caa1a7c8f6766c5ed4965f9be72 else 0) else (if j = 377 then 0x800017490f91664802776f1f049e629766f else 0))) else (if j < 403 then (if j < 397 then (if j = 378 then 0x800015ad1e90a5c95e81695c455e5d98e81 else 0) else (if j = 397 then 0x80391839ba391b5ffda047d48badc8e1d62 else 0)) else (if j < 404 then (if j = 403 then 0x803ff701aa44a88fa1023eef962d58fad47 else 0) else (if j = 404 then 0x803ff775bc46e7cfa8d53ff085c55cf695a else 0)))) else (if j < 409 then (if j < 407 then (if j < 406 then (if j = 405 then 0x803f3745b452a01ffd24442f45856cf9151 else 0) else (if j = 406 then 0x803f27cdb153e1bffce63f31b5256bf7560 else 0)) else (if j < 408 then (if j = 407 then 0x803fe7418e5626cffcd138b1b5bd55fe14f else 0) else (if j = 408 then 0x803ef7417f57e0effd3c3f3075a962fd942 else 0))) else (if j < 411 then (if j < 410 then (if j = 409 then 0x803f18398c4662cffd15432fd5b967f5155 else 0) else (if j = 410 then 0x803ec8759f47e25ffcf345b055696dee96c else 0)) else (if j < 412 then (if j = 411 then 0x803d28697e581c8ffd3945f0752d7af0d61 else 0) else (if j = 412 then 0x803dd80582579aeffd6b49ee757978f4551 else 0))))))) else (if j < 534 then (if j < 497 then (if j < 489 then (if j < 417 then (if j < 415 then (if j = 414 then 0x803ef79d6d5da1cffd12432ee5d563f7159 else 0) else (if j < 416 then (if j = 415 then 0x803ed7d9655ee41ffce0426fb5bd63ef573 else 0) else (if j = 416 then 0x800015e220965fd3a3282a6dfac9c59f591 else 0))) else (if j < 420 then (if j < 419 then (if j = 417 then 0x800015863a9f5774a749282dfb09b5a218f else 0) else (if j = 419 then 0x80001581fa9b593653112f6c2aedb2a1599 else 0)) else (if j < 488 then (if j = 420 then 0x8000156a28a01b8606c529ea3ba9c1985b3 else 0) else (if j = 488 then 0x800016264eca556731e2661ebbd97b7be1d else 0)))) else (if j < 493 then (if j < 490 then (if j = 489 then 0x800016ce04c4547841e5629e7bbd7f80220 else 0) else (if j < 491 then (if j = 490 then 0x8000158209d1956885de649edbc1737fe1c else 0) else (if j = 491 then 0x8000162e26bb99b781e8661ecb917a7fe1e else 0))) else (if j < 495 then (if j < 494 then (if j = 493 then 0x8000161e20af56787a1965209ac18381a29 else 0) else (if j = 494 then 0x800015f1fcc097b79e25649e9b91777f62b else 0)) else (if j < 496 then (if j = 495 then 0x800014e629cd98675210671eabc96d7d624 else 0) else (if j = 496 then 0x800015321ad513a7aa2565debbc1727be2b else 0))))) else (if j < 526 then (if j < 500 then (if j < 498 then (if j = 497 then 0x800015aa4dab5a075a2668a09abd7f7f62a else 0) else (if j < 499 then (if j = 498 then 0x80001625ddac1958f21a64a03ab58085229 else 0) else (if j = 499 then 0x80001589d0c2d579022f63df6b2d788222e else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0x8000155208b01c87a633681fcaf17581e2c else 0) else (if j = 501 then 0x800014ee0db159f89e2d6760da9d768322b else 0)) else (if j < 510 then (if j = 502 then 0x8000159a08a858f82e5766a0ca697f8163a else 0) else (if j = 510 then 0x803ff6c58f6a944b031b0d6e0971a482aec else 0)))) else (if j < 530 then (if j < 528 then (if j < 527 then (if j = 526 then 0x800013b3939be3783cd25ffaa5ee4c6fd4e else 0) else (if j = 527 then 0x8000139f3c91a3e9051c60f5a6764478d5b else 0)) else (if j < 529 then (if j = 528 then 0x800013ab458ee418bd296177163e4976556 else 0) else (if j = 529 then 0x80001383619865f850ef60f8063a5072154 else 0))) else (if j < 532 then (if j < 531 then (if j = 530 then 0x800012f3269725985953637596864b76154 else 0) else (if j = 531 then 0x8000137fe27c60e9a8db8f1a8942927dd3c else 0)) else (if j < 533 then (if j = 532 then 0x800013fb4e82a429012c8cdac916897e952 else 0) else (if j = 533 then 0x800013237d7a22b9d53888dbd92e8a81d3c else 0)))))) else (if j < 754 then (if j < 711 then (if j < 566 then (if j < 535 then (if j = 534 then 0x800014339a795f899d1b8e1aa92a817fd4d else 0) else (if j < 546 then (if j = 535 then 0x800014f39d8d1de86500985919127879966 else 0) else (if j = 546 then 0x8000151b638122991ce78e5a2926857cd5d else 0))) else (if j < 600 then (if j < 599 then (if j = 566 then 0x80001a619d7e230741d571f2c64a4d6ad88 else 0) else (if j = 599 then 0x800014a3219361f8a92660f636623f77962 else 0)) else (if j < 605 then (if j = 600 then 0x8000135f72a122b80d0961b8e6424471152 else 0) else (if j = 605 then 0x8000142afa9c2657595163b5c67a4d7315e else 0)))) else (if j < 742 then (if j < 712 then (if j = 711 then 0x800016417ab25d6aa9b56829e80daeb1557 else 0) else (if j < 741 then (if j = 712 then 0x8000149d53ca1dfb85a8686c67b5a1b4d46 else 0) else (if j = 741 then 0x803be7f168b779929981005d0d732799d4a else 0))) else (if j < 744 then (if j < 743 then (if j = 742 then 0x803c982531a97982ddd1005dcd234b9653c else 0) else (if j = 743 then 0x803a48617ab6f823a52a005ded6f1297d5a else 0)) else (if j < 753 then (if j = 744 then 0x803b88b54dacb9114def005c8d872d99d45 else 0) else (if j = 753 then 0x803d06fdc6b73a25b095005eed173394951 else 0))))) else (if j < 768 then (if j < 759 then (if j < 756 then (if j = 754 then 0x803de53dfeb5f9a5d8d1005e6d374696138 else 0) else (if j < 758 then (if j = 756 then 0x803e25b5e2a8ba44f532005e6d176295527 else 0) else (if j = 758 then 0x803ab7e164aff75299ca005ced9b279a540 else 0))) else (if j < 762 then (if j < 760 then (if j = 759 then 0x803b675dadaf3803596b005cadb33596142 else 0) else (if j = 760 then 0x803f25f9eba6fb07308400602ca3669053a else 0)) else (if j < 763 then (if j = 762 then 0x803e55561dabf8079c7d005eed4b508e542 else 0) else (if j = 763 then 0x800018123c7c5c3a717a5ee7f8d5a2b6d5d else 0)))) else (if j < 773 then (if j < 771 then (if j < 770 then (if j = 768 then 0x800015ee05a49abb896d61aaa84d95b994e else 0) else (if j = 770 then 0x8000164dbab1176b71a862eb482594b994b else 0)) else (if j < 772 then (if j = 771 then 0x800014b1dfb05bcb5dac63ab28219db614f else 0) else (if j = 772 then 0x8000166a64805acb099e5f29089d99b915a else 0))) else (if j < 776 then (if j < 774 then (if j = 773 then 0x8000158a4fa055ac31775e2b786584bf546 else 0) else (if j = 774 then 0x8000143e0fb6582c817660ac883184bd541 else 0)) else (if j < 777 then (if j = 776 then 0x8000175a3b8e963b1d975ea988b591b9557 else 0) else (if j = 777 then 0x800018f6b96119aa955258e739918cba15b else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 181 oHint uHint (181+k)) 592 10 := by
  decide +kernel


theorem checked : Rows 181 182 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row181

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
