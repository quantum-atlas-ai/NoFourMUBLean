import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row255

private def oHint (j : Nat) : Nat := (if j < 694 then (if j < 633 then (if j < 603 then (if j < 601 then (if j < 599 then (if j = 492 then 0xa3103ffdfd3a6ba5c8ef87532a6b4e8f09a else 0) else (if j = 599 then 0x512daffcfb8c09f4a30a891d57c1007933b else 0)) else (if j < 602 then (if j = 601 then 0x4d2c7ffce18acf2416f98a5e17a4e37d73c else 0) else (if j = 602 then 0x4e6c2ffd24884a743f03831cd7c5087db3f else 0))) else (if j < 606 then (if j < 604 then (if j = 603 then 0x4a6b9ffcee874d649af7851da7cce67b354 else 0) else (if j = 604 then 0x4f6c7ffd2e8d09c446ed869bc855057d723 else 0)) else (if j < 607 then (if j = 606 then 0x4aaa1ffcde8d4f2432ea7be067c8f584f19 else 0) else (if j = 607 then 0x472bdffd148c4e93bae1855c1858d28034a else 0)))) else (if j < 689 then (if j < 635 then (if j < 634 then (if j = 633 then 0x71896ffcb05bd9ac3144e4cbf545b9d5d4e else 0) else (if j = 634 then 0x7586afecca5816ece93dffc4657dbcd594c else 0)) else (if j < 688 then (if j = 635 then 0x7cc89ffc8f569a3ca154fa4a5501c3cbd40 else 0) else (if j = 688 then 0x81ca9f24c460d9fc394affca0495ccbf172 else 0))) else (if j < 691 then (if j < 690 then (if j = 689 then 0x7a091ffcbd5b998c4535f5ca5499c7cf957 else 0) else (if j = 690 then 0x7d8acffcc458db0b994ae2d0844dd7cc54f else 0)) else (if j < 692 then (if j = 691 then 0x8188effcd456192c0d48f0cbf4b9e6cc937 else 0) else (if j < 693 then (if j = 692 then 0x870b2ffcd4505b8b9d53ec1033e1edc953f else 0) else (if j = 693 then 0x85cb3ffc9a569c3bf154f60e542ddbc2d4d else 0)))))) else (if j < 703 then (if j < 698 then (if j < 696 then (if j < 695 then (if j = 694 then 0x89cb6fc09b5c1bcbf152ffcdd3d9dbba965 else 0) else (if j = 695 then 0x8b8b1ffcb9545c1bd545ff4f031de1c0962 else 0)) else (if j < 697 then (if j = 696 then 0x894a0ffcbd549a8bf950f88e1411e8c3142 else 0) else (if j = 697 then 0x8949effcc8461bbc5557f64d9481eec851c else 0))) else (if j < 700 then (if j < 699 then (if j = 698 then 0x8e4bfffc8c50dcbc096bfd4dd471edba138 else 0) else (if j = 699 then 0x8f8d6ffca04d5d7b8976ec928445f6b8d37 else 0)) else (if j < 701 then (if j = 700 then 0x918d5ffc93529dcb9566fdcfc3a5efb5d57 else 0) else (if j < 702 then (if j = 701 then 0x924e5ffc77571e1b6d75f691c409f1ae558 else 0) else (if j = 702 then 0x944bdff0cd4c1babcd5effcf8375f9ba146 else 0))))) else (if j < 745 then (if j < 705 then (if j < 704 then (if j = 703 then 0x91cd5ffcc0471d9b896df292e361f1bb54a else 0) else (if j = 704 then 0x944e3f5cd0525d7b715fffd0334df0b0572 else 0)) else (if j < 706 then (if j = 705 then 0x984ecffcbd421e4b6981f61223ca04b313c else 0) else (if j = 706 then 0x99d0bffca34b5faadd82f692a3d603a715f else 0))) else (if j < 747 then (if j < 746 then (if j = 745 then 0x9acecffcd63b9e9b8d72fed1c33dfcb1550 else 0) else (if j = 746 then 0x9b8ffee5213c1efba561ffd21315f4ab171 else 0)) else (if j < 748 then (if j = 747 then 0x9e11fffcf42ce0cb018ef1d3442a0aa654d else 0) else (if j < 749 then (if j = 748 then 0x9d118f013035a0ab3964ffd0a39dfaa4d78 else 0) else (if j = 749 then 0x9e921e117f2aa04bb963ffd103b5f4a297a else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 403 then (if j < 283 then (if j < 274 then (if j < 270 then (if j = 268 then 0x80001efe154f615409d8eb634215f149280 else 0) else (if j < 271 then (if j = 270 then 0x8002fffddd43243455c2e0e60259e847e7e else 0) else (if j = 271 then 0x80001d81e64464251e20daa2b2ca074ce7c else 0))) else (if j < 279 then (if j < 278 then (if j = 274 then 0x80001995a678e84302ca656129a2356d60f else 0) else (if j = 278 then 0x80001965936fadd32eac6421a98a416a610 else 0)) else (if j < 282 then (if j = 279 then 0x800019859d8232c2ca20625fba063b6ea0d else 0) else (if j = 282 then 0x800019e98678f1d18e9d63a069b6486a218 else 0)))) else (if j < 291 then (if j < 285 then (if j < 284 then (if j = 283 then 0x800019bdc3712f63125063e28952476ce02 else 0) else (if j = 284 then 0x800019898e8779c2c9ab601eda42466ea0b else 0)) else (if j < 287 then (if j = 285 then 0x80001a05838b7b1181c65f9eda22546ce0f else 0) else (if j = 287 then 0x80001d95f34d22751609dca3b289ff4d679 else 0))) else (if j < 389 then (if j < 347 then (if j = 291 then 0x80001a29787bb4234203685e4a0a436be0f else 0) else (if j = 347 then 0x800018917d869f0a65b5aa54433e9584299 else 0)) else (if j < 397 then (if j = 389 then 0x8039f8613d5b581ffdbf676dc3adc6da96a else 0) else (if j = 397 then 0x803bf7d9763ea32ffd6c5a3113f5acdb96c else 0))))) else (if j < 457 then (if j < 410 then (if j < 405 then (if j < 404 then (if j = 403 then 0x803c1811c94e59fffd56734aaaf596f396b else 0) else (if j = 404 then 0x803b0859ea4b5a4ffd2973c87b55a2edd7f else 0)) else (if j < 409 then (if j = 405 then 0x803b1839d15a92dffd886c0c4b0da7efd68 else 0) else (if j = 409 then 0x803b28e9b44fd5effd736e8bdb21a3ed170 else 0))) else (if j < 414 then (if j < 412 then (if j = 410 then 0x803a1905d84b96affd4a6d8a3b7dace7183 else 0) else (if j = 412 then 0x803b98ad93628dfffddc65cfdadda7f0155 else 0)) else (if j < 448 then (if j = 414 then 0x803bd8558464d55ffd806c4e1ab196f156b else 0) else (if j = 448 then 0x800014663ccd1398a22073555d25737963c else 0)))) else (if j < 562 then (if j < 481 then (if j < 479 then (if j = 457 then 0x800014a667c29597623b7894ccf97875e44 else 0) else (if j = 479 then 0x800017f135bed2d97a43d50838817c90e46 else 0)) else (if j < 486 then (if j = 481 then 0x800017d519cd1368ba52d907989d748de4b else 0) else (if j = 486 then 0x800017c90ac691b99265d546e8d16a91e53 else 0))) else (if j < 573 then (if j < 570 then (if j = 562 then 0x80001c8551792105d622cbc4aa665d5922c else 0) else (if j = 570 then 0x80001a9d2b8266962631b6c9c9f66b5c62d else 0)) else (if j < 737 then (if j = 573 then 0x80001c255e88a1e5adeac845fa7a5f5a21a else 0) else (if j = 737 then 0x8000150a1eadd74bc5837b213911acacd68 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 255 oHint uHint (255+k)) 512 16 := by
  decide +kernel


theorem checked : Rows 255 256 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row255

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
