import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row242

private def oHint (j : Nat) : Nat := (if j < 697 then (if j < 689 then (if j < 633 then (if j < 604 then (if j = 603 then 0x45294ffca3858e74bb2b719989ccc785f5b else 0) else (if j < 607 then (if j = 604 then 0x4ca99ffce789caf4871c77d6da38f285b26 else 0) else (if j = 607 then 0x43298ffcce8a8fa3cb1577973a2cb788f52 else 0))) else (if j < 635 then (if j < 634 then (if j = 633 then 0x7ccaeffce350dc7b5546d0525561ccce93b else 0) else (if j = 634 then 0x8208effcf14e9abbdd3ce84d6555d3c9d37 else 0)) else (if j < 688 then (if j = 635 then 0x864afffcbd4f1ccba958dfd2b515d1c2d33 else 0) else (if j = 688 then 0x8a4a5ffcc753dbfbc541f2112435cdbed4e else 0)))) else (if j < 693 then (if j < 691 then (if j < 690 then (if j = 689 then 0x834aaffce8505c4b753cdfd1a4a5d1ca143 else 0) else (if j = 690 then 0x858bcffcf14d9d1b014cced5f485decb13a else 0)) else (if j < 692 then (if j = 691 then 0x8a8aaffcfe4b9bfb4d49dad294d5f3c6d26 else 0) else (if j = 692 then 0x8d8c1ffcf945dd6b1d57d815a411ecc952d else 0))) else (if j < 695 then (if j < 694 then (if j = 693 then 0x8bcccffcc04d9e2b3d5fde15844ddabfd3f else 0) else (if j = 694 then 0x8f8cbffcb7525d8b455be6d5d3e9d8b8950 else 0)) else (if j < 696 then (if j = 695 then 0x908c6ffcdd4b1ddb3552e516835dd8c0550 else 0) else (if j = 696 then 0x8fcbeffce54b9ccb3d57ded55445ecbf533 else 0))))) else (if j < 705 then (if j < 701 then (if j < 699 then (if j < 698 then (if j = 697 then 0x8f4c2ffce0425dcb7164dbd52499f3c3516 else 0) else (if j = 698 then 0x930e2ffca44d1e9b3577e1165489eeb4931 else 0)) else (if j < 700 then (if j = 699 then 0x934f3ffcbc485efadd81d2595489f3b6530 else 0) else (if j = 700 then 0x94cf1ffcab4c9f6add7ae0d7f3e1e6b394c else 0))) else (if j < 703 then (if j < 702 then (if j = 701 then 0x95108ffc8e541f6aa587d75a4451ecab14f else 0) else (if j = 702 then 0x984d9ffce7459d7b156ae31743bdf4b8138 else 0)) else (if j < 704 then (if j = 703 then 0x954ebffcd6419efaf97ad79993c5e6bb93d else 0) else (if j = 704 then 0x984e9ffccb491edaf16be957e349e0b2d59 else 0)))) else (if j < 746 then (if j < 730 then (if j < 706 then (if j = 705 then 0x99d0fffcc5411fda9997d59a442dfcb0538 else 0) else (if j = 706 then 0x9a133ffca34ca109f5a1d15be44dfba3d59 else 0)) else (if j < 745 then (if j = 730 then 0xb154dd66a0006cb196e19be445025b21f1b else 0) else (if j = 745 then 0x9b513ffcd53d200aa192d89ab3ddefae94c else 0))) else (if j < 748 then (if j < 747 then (if j = 746 then 0x9ed09ffcee36206b0178e35a5355e0ae557 else 0) else (if j = 747 then 0x9b559ffcd339a219b5bac1dd84f206a0d54 else 0)) else (if j < 749 then (if j = 748 then 0x9d937ffcf135624a258fd95ab40deca4168 else 0) else (if j = 749 then 0xa1134ffd1e23a21abd88dd5a7415e3a4561 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 449 then (if j < 290 then (if j < 277 then (if j < 269 then (if j < 267 then (if j = 266 then 0x80001eaa33402154c1e0d4a1f4c5cd3ea97 else 0) else (if j < 268 then (if j = 267 then 0x80001ebe0240e3044e0ad661748dd63d6a1 else 0) else (if j = 268 then 0x80001e86184e217449e8d2e29481d041a96 else 0))) else (if j < 274 then (if j < 271 then (if j = 269 then 0x80001e761b3961a53dfcd0a2a4a9d63f298 else 0) else (if j = 271 then 0x80001d25ea4164654e2fc76164f1ec43e96 else 0)) else (if j < 275 then (if j = 274 then 0x800019ad7280e9b2cad070cf3db6075d26a else 0) else (if j = 275 then 0x800018f1908065c482b66dd10d7a026125c else 0)))) else (if j < 282 then (if j < 279 then (if j < 278 then (if j = 277 then 0x800019a5837ea754ae7a740fdd7a015fe5c else 0) else (if j = 278 then 0x800019756077eed30ab56f0fdda61459e6b else 0)) else (if j < 280 then (if j = 279 then 0x800019916a89f332ce2a71ccfe26095da6b else 0) else (if j = 280 then 0x800019418b8a6d54e9f1724e0df9f962a5d else 0))) else (if j < 284 then (if j < 283 then (if j = 282 then 0x800019e95281729196a3704d6dfe1959276 else 0) else (if j = 283 then 0x800019b59179f0131a56700fcd7e1a5da5e else 0)) else (if j < 285 then (if j = 284 then 0x800019895b8f3992f5b9720b8e62135ce6a else 0) else (if j = 285 then 0x800019ed4d93ba71d1d771cb1e42255c66c else 0))))) else (if j < 410 then (if j < 312 then (if j < 309 then (if j < 291 then (if j = 290 then 0x80001f3e0544a25501b6d6629469d03f296 else 0) else (if j = 291 then 0x80001a294284b4a35208798b5e1a1159e6e else 0)) else (if j < 310 then (if j = 309 then 0x800018d9b3786d252e1b6c123d3a0d6264f else 0) else (if j = 310 then 0x800018f9b77f7375019d6c108d7e1563a4d else 0))) else (if j < 390 then (if j < 373 then (if j = 312 then 0x80001949818d74a505746fce0e020563257 else 0) else (if j = 373 then 0x80001681fb972034a6da48dcad05af915e4 else 0)) else (if j < 409 then (if j = 390 then 0x803898556b43a0bffd694e6397b97fe2d95 else 0) else (if j = 409 then 0x80393965cc5256df315c8c801c7d6ed71e7 else 0)))) else (if j < 445 then (if j < 443 then (if j < 442 then (if j = 410 then 0x8037b979f05017cf01388d801c6580cf9f5 else 0) else (if j = 442 then 0x800015fa0ba2cf464368425ddd2193961e8 else 0)) else (if j < 444 then (if j = 443 then 0x8000154e70b65946ba2c94ce0e15495e687 else 0) else (if j = 444 then 0x800014de76d593673a08960acf653657e8c else 0))) else (if j < 447 then (if j < 446 then (if j = 445 then 0x8000158278c45456ae3394cc3eb14659e90 else 0) else (if j = 446 then 0x800014ea38cb13e80633914cbeb53a5d692 else 0)) else (if j < 448 then (if j = 447 then 0x8000154a70c196174e11950d7e65465be85 else 0) else (if j = 448 then 0x8000141e4ce450884217934baf5d2e58a8e else 0)))))) else (if j < 506 then (if j < 462 then (if j < 455 then (if j < 453 then (if j < 451 then (if j = 449 then 0x800017020b945aa35b61459bad39a98f202 else 0) else (if j = 451 then 0x80001659f09b1714977643dccd359992df8 else 0)) else (if j < 454 then (if j = 453 then 0x8000168e0a93a4f332e6475c4d31bd8f1e1 else 0) else (if j = 454 then 0x800016f6369655034f8e46db9d4da5901f8 else 0))) else (if j < 457 then (if j < 456 then (if j = 455 then 0x800016be18970df487db405cdd2d909360d else 0) else (if j = 456 then 0x8000154e5dd25007c22792cc9ed14159690 else 0)) else (if j < 460 then (if j = 457 then 0x8000145a80d812a6da38968b7f3d3355e95 else 0) else (if j = 460 then 0x8036f3b62a68d976c3ff9e8a28fd5b67fac else 0)))) else (if j < 486 then (if j < 465 then (if j < 463 then (if j = 462 then 0x8036750639591b85afff9a09c95d61687a2 else 0) else (if j = 463 then 0x803654ae2465195627ff9e09790d6869fa0 else 0)) else (if j < 481 then (if j = 465 then 0x803804a22764596637ff964b093958677b4 else 0) else (if j = 481 then 0x800017910bcf53c8aa69d8c968fd3886273 else 0))) else (if j < 504 then (if j < 503 then (if j = 486 then 0x80001778fcc912297e7cd648e909318ba75 else 0) else (if j = 503 then 0x8000154a32aa1a579e538f503d614963e8e else 0)) else (if j < 505 then (if j = 504 then 0x8000153e3bb4d6d8123e8fcf9db54861e8c else 0) else (if j = 505 then 0x8000140a4cc617479e4c92ce1e55345da93 else 0))))) else (if j < 565 then (if j < 553 then (if j < 520 then (if j < 509 then (if j = 506 then 0x800014be7cb8d8e65e56948ecded435ca91 else 0) else (if j = 509 then 0x803914ee0d5c589703ff934c391150637cf else 0)) else (if j < 548 then (if j = 520 then 0x800012cfb38f20a9c0eed0c94ab638541ee else 0) else (if j = 548 then 0x800015ead19aa32615946aeb495a4261183 else 0))) else (if j < 563 then (if j < 562 then (if j = 553 then 0x8000171ee096dc16d58b6a2cd90a3f61d82 else 0) else (if j = 562 then 0x80001d0d4a77dfa5e61ce8c23a763c40a5d else 0)) else (if j < 564 then (if j = 563 then 0x80001b6506816406ea20d1866a7e444465c else 0) else (if j = 564 then 0x80001b493b7564368237d105aa5e4647e62 else 0)))) else (if j < 571 then (if j < 569 then (if j < 567 then (if j = 565 then 0x80001ba94482a3166df8d7852a864545a52 else 0) else (if j = 567 then 0x80001d9575819c75b1e7f0c10a9a363fe52 else 0)) else (if j < 570 then (if j = 569 then 0x80001be152859fd68dfcd9855a8e3745a53 else 0) else (if j = 570 then 0x80001af5218165c6422fcbc6ba665048658 else 0))) else (if j < 573 then (if j < 572 then (if j = 571 then 0x80001afd368ce356a9f7cdc77a8a414824c else 0) else (if j = 572 then 0x80001b95347fe2662e34d405ca6a3f46e5d else 0)) else (if j < 710 then (if j = 573 then 0x80001ca15b87e085bde2e4435a9a404224a else 0) else (if j = 710 then 0x80358aae2e745f73ce69ffc9191dd44523d else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 242 oHint uHint (242+k)) 528 13 := by
  decide +kernel


theorem checked : Rows 242 243 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384))) (append_segment (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)) (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))))))

end Row242

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
