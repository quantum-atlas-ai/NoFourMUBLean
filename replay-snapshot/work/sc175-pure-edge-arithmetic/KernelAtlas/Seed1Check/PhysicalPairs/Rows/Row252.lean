import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row252

private def oHint (j : Nat) : Nat := (if j < 695 then (if j < 635 then (if j < 606 then (if j < 603 then (if j < 492 then (if j = 491 then 0xa791cffdf147ec75e4b18cd18a2f61854bf else 0) else (if j = 492 then 0xa8518ffdf8406aa5e4e69110ba8f54894a1 else 0)) else (if j < 604 then (if j = 603 then 0x47a92ffccb86ce24b70874dc28d4dc85f4a else 0) else (if j = 604 then 0x4daa0ffd0f8cca7462fb791979690087319 else 0))) else (if j < 633 then (if j < 607 then (if j = 606 then 0x48a7affcbb8c4fc45efa6ade5904ec8fb0f else 0) else (if j = 607 then 0x45298ffcf68c0f33caf178da1948cb89345 else 0)) else (if j < 634 then (if j = 633 then 0x78088ffccd4f99cc594ae48c3595c0d5133 else 0) else (if j = 634 then 0x7c85eff0e24b173d2143ffc525b5c5d352f else 0)))) else (if j < 691 then (if j < 689 then (if j < 688 then (if j = 635 then 0x82c7fffcab4a5a3cdd5af90b2549c6ca926 else 0) else (if j = 688 then 0x86c9af30d75519bc9150ffcac4c1c9bf95a else 0)) else (if j < 690 then (if j = 689 then 0x80083ffcd64f598c853cf54ae4d5c9cfd3d else 0) else (if j = 690 then 0x8309cffcdd4d1aebe54de2d0b495d6ce134 else 0))) else (if j < 693 then (if j < 692 then (if j = 691 then 0x8787fffced49193c614af14c34fde9ccd1b else 0) else (if j = 692 then 0x8c0a3ffcea455b5bf555eb90b419e9cbd24 else 0)) else (if j < 694 then (if j = 693 then 0x8a8a8ffcb14b1c0c395af4cf3469d6c4135 else 0) else (if j = 694 then 0x8e8a5fd4ae501b5c5d55ffceb405d3bc94c else 0))))) else (if j < 703 then (if j < 699 then (if j < 697 then (if j < 696 then (if j = 695 then 0x908a1ffccd495bac3d48fdd0334dd7c3549 else 0) else (if j = 696 then 0x8e892ffcd5485a5c6153f84ea44de5c4528 else 0)) else (if j < 698 then (if j = 697 then 0x8e497ffcda3c5bac895ef44ee4b1edc8105 else 0) else (if j = 698 then 0x928b8ffc9f465c9c4d71facf34ade9ba521 else 0))) else (if j < 701 then (if j < 700 then (if j = 699 then 0x93cccffcb4431d4bd97aead38485efba51f else 0) else (if j = 700 then 0x958cbffca5485d8be96dfad143dde5b7941 else 0)) else (if j < 702 then (if j = 701 then 0x960ddffc894d1dcbc579f3d32449e6af942 else 0) else (if j = 702 then 0x994adffcdd40db4c455eff10939df1bc92a else 0)))) else (if j < 745 then (if j < 705 then (if j < 704 then (if j = 703 then 0x960c8ffcd03ddd4be96fefd4339de7be530 else 0) else (if j = 704 then 0x98cd0f90d5479cfbf160ffd1835de2b4558 else 0)) else (if j < 706 then (if j = 705 then 0x9bce6ffcc9399e2bb187f193f405fab4d26 else 0) else (if j = 706 then 0x9cd08ffcac435f6b2589f094a41df7a8d4a else 0))) else (if j < 747 then (if j < 746 then (if j = 745 then 0x9e4e7ffcdc34de5bd57af7942389efb3939 else 0) else (if j = 746 then 0xa14e7f950530de9c3960ffd41301e5b1d4a else 0)) else (if j < 748 then (if j = 747 then 0x9fd28ffcee2aa0bb059de456a49202a6d3b else 0) else (if j < 749 then (if j = 748 then 0xa2902ffd0629209ba567ff52f381edab150 else 0) else (if j = 749 then 0xa5907f71441ae05c3964ffd3b385e7aa54b else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 403 then (if j < 312 then (if j < 279 then (if j < 269 then (if j < 267 then (if j = 266 then 0x80001e1a2f47a144f5dec4a2f499ea54260 else 0) else (if j < 268 then (if j = 267 then 0x80001e36024822c48a04c662546df15326b else 0) else (if j = 268 then 0x80001dfa1653e1548de5c3e36459eb56262 else 0))) else (if j < 274 then (if j = 269 then 0x80001dee184161756df8c2236485ef53e64 else 0) else (if j < 278 then (if j = 274 then 0x80001989937ea8e306bf5f975c622770217 else 0) else (if j = 278 then 0x800019518175ae433ea25e57dc56336d617 else 0)))) else (if j < 284 then (if j < 282 then (if j = 279 then 0x800019758987b2f2ea165e953cde2c71a15 else 0) else (if j < 283 then (if j = 282 then 0x800019d1727f3241aa925dd5dcaa396d61f else 0) else (if j = 283 then 0x800019a1b0776fd336425e982c2e387060a else 0))) else (if j < 291 then (if j < 285 then (if j = 284 then 0x800019757a8d39c2fda25d93dd263771a12 else 0) else (if j = 285 then 0x800019e56c91bad1c5bf5d53ad024670216 else 0)) else (if j < 310 then (if j = 291 then 0x80001a156382747365f46553acde346ea16 else 0) else (if j = 310 then 0x800018e9d37d738511885b186c4e3374dfe else 0))))) else (if j < 389 then (if j < 380 then (if j < 374 then (if j = 312 then 0x80001931a08b34b51d5c5e159ce22574a0a else 0) else (if j < 379 then (if j = 374 then 0x800015764a8baa96cdcc39a53bfde69e970 else 0) else (if j = 379 then 0x8038f87932585c0ffd904a6b662da6e2567 else 0))) else (if j < 382 then (if j = 380 then 0x8039f8616c459f7ffd724baa8669a0e2566 else 0) else (if j < 383 then (if j = 382 then 0x803a080d6559df4ffd3d48eb56319fe2974 else 0) else (if j = 383 then 0x803c47d59b4523bffd22472ae66592e9565 else 0)))) else (if j < 393 then (if j < 390 then (if j = 389 then 0x8039382942581a1ffdb350e8c675a3e4561 else 0) else (if j < 392 then (if j = 390 then 0x8039f83965451ffffd7c52a716f199e2168 else 0) else (if j = 392 then 0x803af7255f581e4ffd934da7c6cd91ee552 else 0))) else (if j < 396 then (if j < 394 then (if j = 393 then 0x803b77bd6544238ffd65496906f58cec951 else 0) else (if j = 394 then 0x8038e8852a535f4ffd764caa168d9dded71 else 0)) else (if j < 397 then (if j = 396 then 0x8039c7a973585d6ffd6c4fa8a6799ee316f else 0) else (if j = 397 then 0x803b17a5723ea41ffd6c476d16418ee3965 else 0)))))) else (if j < 457 then (if j < 411 then (if j < 406 then (if j < 404 then (if j = 403 then 0x803d0855d14d593ffd4f72449c4597f6174 else 0) else (if j < 405 then (if j = 404 then 0x803bf89df24a197ffd227442ac7da4ef589 else 0) else (if j = 405 then 0x803c087dd959920ffd826c85bc69a8f1971 else 0))) else (if j < 409 then (if j = 406 then 0x803b48d1d95893cffd556ec2fccdadedd86 else 0) else (if j < 410 then (if j = 409 then 0x803c4925bd4ed51ffd6d6ec57c65a4ef17a else 0) else (if j = 410 then 0x803b2941e14a95dffd4470447c79b0e7d8f else 0)))) else (if j < 444 then (if j < 412 then (if j = 411 then 0x803bb93d9d5f4f2ffdaa6945dcb9acee174 else 0) else (if j < 414 then (if j = 412 then 0x803cc8ed9b61cd1ffdd866889c5da6f255f else 0) else (if j = 414 then 0x803ce8918b63d49ffd7a6d07bbf997f3575 else 0))) else (if j < 448 then (if j < 446 then (if j = 444 then 0x8000152a62c9d52782047cd00e3d7c72639 else 0) else (if j = 446 then 0x8000153628bf55c8422c79120d857e76e42 else 0)) else (if j < 456 then (if j = 448 then 0x800014623dd75278761479d0be45727363d else 0) else (if j = 456 then 0x800015864bc5d2380a217991edad8373a40 else 0))))) else (if j < 567 then (if j < 505 then (if j < 481 then (if j = 457 then 0x800014a26bcc94772a317dd04e217870244 else 0) else (if j < 486 then (if j = 481 then 0x800017bd18cad398d65bc7ca39016a93644 else 0) else (if j = 486 then 0x800017b108c551e9a66dc5c999155f9764c else 0))) else (if j < 562 then (if j = 505 then 0x800014623bbb18b7e2447b92ed357776646 else 0) else (if j < 563 then (if j = 562 then 0x80001ca15b7aa085d614cc04aa8e5d59a1f else 0) else (if j = 563 then 0x80001b111d832486ca18b9090a725f5b623 else 0)))) else (if j < 573 then (if j < 570 then (if j = 567 then 0x80001d1582835da5ade3d2437abe5959a13 else 0) else (if j < 572 then (if j = 570 then 0x80001ab13583a6262226b4893a5a695de22 else 0) else (if j = 572 then 0x80001b414781e316162bbb484a6a5b5d625 else 0))) else (if j < 737 then (if j < 710 then (if j = 573 then 0x80001c456889a175a9ddc905aaae605a60e else 0) else (if j = 710 then 0x80386ada436be1a35268ffc2e9e5f253617 else 0)) else (if j < 738 then (if j = 737 then 0x8000150e2dac56ebd97a719beae59bb4563 else 0) else (if j = 738 then 0x8000149e7a95584bd98f749a9ac99bb4172 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 252 oHint uHint (252+k)) 528 3 := by
  decide +kernel


theorem checked : Rows 252 253 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384))) (append_segment (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)) (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))))))

end Row252

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
