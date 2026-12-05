import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row156

private def oHint (j : Nat) : Nat := (if j < 570 then (if j < 201 then (if j < 199 then (if j < 197 then (if j = 196 then 0x401a6c081d72229ad65fa1da4d26688a801 else 0) else (if j = 197 then 0x421aeb101272264a7e81a11b9cb6658dc01 else 0)) else (if j < 200 then (if j = 199 then 0x46584b04087928d9aa7f981acd129089401 else 0) else (if j = 200 then 0x4859aab0017267ba62979c9c2c5e708dc13 else 0))) else (if j < 205 then (if j < 204 then (if j = 201 then 0x4556fbe42b6e2699967d98197d4a9989001 else 0) else (if j = 204 then 0x4b986b2c0172675a368c965b5c9e868bc1c else 0)) else (if j < 206 then (if j = 205 then 0x42d7ec24186fe32aa66c9e99ed427d88c01 else 0) else (if j < 569 then (if j = 206 then 0x47d7fb200180666a5a599b5b6cfa818680b else 0) else (if j = 569 then 0xc71eef43ff275ce454a8d2b4d5b6b41b8e2 else 0))))) else (if j < 778 then (if j < 572 then (if j < 571 then (if j = 570 then 0xc8de1e9bff17e2841cc7d334a58ec11c8e0 else 0) else (if j = 571 then 0xc89e9f4fff25ded4189ed4b4c592b31a4ec else 0)) else (if j < 766 then (if j = 572 then 0xc61ede13ff24dfd448d5d17425b2b11fce7 else 0) else (if j < 767 then (if j = 766 then 0xaca672228364e50982b97a21cbee6a0069d else 0) else (if j = 767 then 0xae26122a7a632479aec67ae39bb65c00699 else 0)))) else (if j < 780 then (if j < 779 then (if j = 778 then 0xaba6e1fe8869e4a996ab7aa1ac027200691 else 0) else (if j = 779 then 0xada6b21a7c66e44946d87a63bbce540069a else 0)) else (if j < 781 then (if j = 780 then 0xac2681d27c6da42992bb7be33bde600068e else 0) else (if j < 782 then (if j = 781 then 0xab6702828867e4495ea578e22c02660069a else 0) else (if j = 782 then 0xaca682627a6a23796abc7aa3fbd25100698 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 415 then (if j < 300 then (if j < 291 then (if j < 282 then (if j < 280 then (if j < 279 then (if j = 277 then 0x800097356093d34633bd9fcc284230223ff else 0) else (if j = 279 then 0x800126915f999ec50f659c8c086237217ff else 0)) else (if j < 281 then (if j = 280 then 0x8000768d5c9cda15ab809e8bd872351fbff else 0) else (if j = 281 then 0x8000178ca5ae22140f97928c88a25224be3 else 0))) else (if j < 284 then (if j < 283 then (if j = 282 then 0x800266e964915e54f3779b8c583634247ff else 0) else (if j = 283 then 0x8000178d868b5d74bf609e8ca84a3524fe6 else 0)) else (if j < 285 then (if j = 284 then 0x800016e566982504bb039b8d087a3d22fdf else 0) else (if j = 285 then 0x800017e18493a6b416c7994ed8863e2c79f else 0)))) else (if j < 295 then (if j < 293 then (if j < 292 then (if j = 291 then 0x800017e55c8e20e52b199e4db86a3424fce else 0) else (if j = 292 then 0x803ffc51a662522c7d7eae97b891d8a1950 else 0)) else (if j < 294 then (if j = 293 then 0x80001a822c936583c59bafa276e21549626 else 0) else (if j = 294 then 0x80001b025f9aebb1c147b46396a20b44a29 else 0))) else (if j < 297 then (if j < 296 then (if j = 295 then 0x80001aa2449c713274ecb5a296421044a45 else 0) else (if j = 296 then 0x80001a8e6ea5b4f118bbb5a3b6120c43e43 else 0)) else (if j < 298 then (if j = 297 then 0x80001a6a82a832224488b3e3b68a0943633 else 0) else (if j < 299 then (if j = 298 then 0x80001a12599fa9a3bd17af22e6da1147a2b else 0) else (if j = 299 then 0x80001a526496e1944d7fae6397221447a13 else 0)))))) else (if j < 315 then (if j < 304 then (if j < 302 then (if j < 301 then (if j = 300 then 0x800019963b99979655eca8e2b7761f4ce07 else 0) else (if j = 301 then 0x80001a264f95aa72f968ade35696134ae2b else 0)) else (if j < 303 then (if j = 302 then 0x80001a56468d9e5491e6abe33726184ba0f else 0) else (if j = 303 then 0x80001aa24b8a68c34981b0e3569a1348228 else 0))) else (if j < 309 then (if j < 305 then (if j = 304 then 0x80001a728d98ecd30cdeb2a4a69a0c44221 else 0) else (if j = 305 then 0x800019624f9460a565a3a823471a1a4d616 else 0)) else (if j < 312 then (if j = 309 then 0x800186a16d945a15639c9e8bf8423a213ff else 0) else (if j < 313 then (if j = 312 then 0x80001705699922c526fc9acdc8963c263c3 else 0) else (if j = 313 then 0x800915123f90233ffc17911478361153b16 else 0))))) else (if j < 335 then (if j < 333 then (if j < 332 then (if j = 315 then 0x800df4d25d8ade1ffc6e8c5758120e602d6 else 0) else (if j = 332 then 0x80001a6a6b93a8b4490bb1a396ce1345e1e else 0)) else (if j < 334 then (if j = 333 then 0x8000199e48975ff6196daaa2c7361c4b215 else 0) else (if j = 334 then 0x800019925b8f27d53935aba346c2184be24 else 0))) else (if j < 337 then (if j < 336 then (if j = 335 then 0x800019da5891d7e6a5c3aa2347761f4ae00 else 0) else (if j = 336 then 0x8000190a539cd37805c1a66317a2244be02 else 0)) else (if j < 398 then (if j = 337 then 0x800019c68197e425810aa5e5971220515e5 else 0) else (if j < 402 then (if j = 398 then 0x800019dae162a5a63129c1d0655e262f3bf else 0) else (if j = 402 then 0x8000188efb5d29960944bf8fe59a262bfcd else 0))))))) else (if j < 547 then (if j < 480 then (if j < 464 then (if j < 462 then (if j < 458 then (if j = 415 then 0x803ffd0d878adf9529d4df9a1631cd59226 else 0) else (if j = 458 then 0x80001a417d4866a75e92add1154a05852d2 else 0)) else (if j < 463 then (if j = 462 then 0x80001921b748e346aeffaad15541ec8aedb else 0) else (if j = 463 then 0x80001871b85e1e76f710a7534531d390acd else 0))) else (if j < 477 then (if j < 465 then (if j = 464 then 0x800018e19b5064177aceaa11956def86adf else 0) else (if j = 465 then 0x800018a59154a1472717aad16521db8aef1 else 0)) else (if j < 478 then (if j = 477 then 0x80001ae2c34fa367193ec2517546252ffb1 else 0) else (if j < 479 then (if j = 478 then 0x800019a6ef4fa9a58960c0cf959e3029fca else 0) else (if j = 479 then 0x800019cebb5aa357ad3bbf12155a1c32fa9 else 0))))) else (if j < 484 then (if j < 482 then (if j < 481 then (if j = 480 then 0x80001982f350ea06f900c1d095462a2cbc7 else 0) else (if j = 481 then 0x800019aa7f63e45651a3b9d125da2f33798 else 0)) else (if j < 483 then (if j = 482 then 0x800019f67655a646dd91bb5155b6333139d else 0) else (if j = 483 then 0x8000198304386a36b55fc0d095922428fcc else 0))) else (if j < 508 then (if j < 485 then (if j = 484 then 0x80001a5e9e49e337dd6ebdd2857a2032b9c else 0) else (if j = 485 then 0x800018768d612816bd98b950e5e62f30fa4 else 0)) else (if j < 509 then (if j = 508 then 0x8000192d9a546027c6d9aa52154de38c6d1 else 0) else (if j < 532 then (if j = 509 then 0x80001969664863b812e1add03541ec866f4 else 0) else (if j = 532 then 0x800014f6589fe918813b6fded9aa55699f5 else 0)))))) else (if j < 642 then (if j < 615 then (if j < 550 then (if j < 549 then (if j = 547 then 0x80001739f49c26a78d7f759e79a23769a01 else 0) else (if j = 549 then 0x80001629cbad6927c171745ea9e2406b9e4 else 0)) else (if j < 614 then (if j = 550 then 0x8000161e019e64f8958b74de69ba3d6b1f5 else 0) else (if j = 614 then 0x80001a66537edcf7e952abdfd8856868230 else 0))) else (if j < 636 then (if j < 616 then (if j = 615 then 0x80001a4e5177e0d70571a9df78997a63a39 else 0) else (if j = 616 then 0x80001a362573e3b7e54eac1e78896c6165d else 0)) else (if j < 637 then (if j = 636 then 0x800018be917e9fb4ba1d93e47879335baae else 0) else (if j < 638 then (if j = 637 then 0x800018f2788e9b55061e8f6408b53c5f2a0 else 0) else (if j = 638 then 0x8000192ea86f229535db98a4c8413f56eac else 0))))) else (if j < 649 then (if j < 645 then (if j < 644 then (if j = 642 then 0x800018d26b84dc450e4691a3c88d3d5c6af else 0) else (if j = 644 then 0x800019165b94d765025b8d6368bd415eeaa else 0)) else (if j < 647 then (if j = 645 then 0x800019729a76ded4c21395a4f859395a2a6 else 0) else (if j = 647 then 0x80001471ec9563fe24dc5ddf67da1dc4d6d else 0))) else (if j < 708 then (if j < 707 then (if j = 649 then 0x800133f9fb9c9cbffcca5ae047d616cb15d else 0) else (if j = 707 then 0x8000182681909c34824f8ce498b932606a4 else 0)) else (if j < 758 then (if j = 708 then 0x8000187657a1d4354275836409114d66688 else 0) else (if j < 762 then (if j = 758 then 0x800016829ea7d6063a367d2629f55f52a8e else 0) else (if j = 762 then 0x800013eb7797535bb1167f24aa3556446cb else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 156 oHint uHint (156+k)) 624 3 := by
  decide +kernel


theorem checked : Rows 156 157 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row156

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
