import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row201

private def oHint (j : Nat) : Nat := (if j < 596 then (if j < 516 then (if j < 514 then (if j < 513 then (if j = 511 then 0xc358788b7133a10685f75cee1289faffd27 else 0) else (if j = 513 then 0xc096e883642d9a46f66c5beb725a09ffd51 else 0)) else (if j < 515 then (if j = 514 then 0xc096b83f7e315736c6935deaa1e212ffd6b else 0) else (if j = 515 then 0xc11878cf70275df6066a5ceb22520effd50 else 0))) else (if j < 519 then (if j < 517 then (if j = 516 then 0xc2da092b5b22a2a61a2a5deca2f1f9ffd20 else 0) else (if j = 517 then 0xc15af913582b9f761245606b92d1f4ffd34 else 0)) else (if j < 589 then (if j = 519 then 0xbf9788678c261b369e745ca972021fffd71 else 0) else (if j < 595 then (if j = 589 then 0xc0d737eb57428f485ea060ab621df5ffd5b else 0) else (if j = 595 then 0xbf59284f513793e7ca9561a9d285f5ffd58 else 0))))) else (if j < 778 then (if j < 766 then (if j < 598 then (if j = 596 then 0xc259687b6f37d9f66266606be239feffd4b else 0) else (if j = 598 then 0xc0d8587b712718d72a865f29325614ffd5e else 0)) else (if j < 767 then (if j = 766 then 0x6e8bf6a7ff344e2a8610cce22284c468bd1 else 0) else (if j = 767 then 0x7a096703ff2cd02ba1afdd62425089747a9 else 0))) else (if j < 780 then (if j < 779 then (if j = 778 then 0x724a06e7ff364cca9e06d6e29280b562fc7 else 0) else (if j = 779 then 0x7d4ad693ff350ecb51d4d761b218aa78fa5 else 0)) else (if j < 781 then (if j = 780 then 0x820766ebff354ceb81cde9e2b20c8c6d799 else 0) else (if j < 782 then (if j = 781 then 0x780ae73bff39cea9f1f0d360c234cb6f3c0 else 0) else (if j = 782 then 0x8848a747ff378f3ad9b4e66081bca57ab8f else 0))))))

private def uHint (j : Nat) : Nat := (if j < 619 then (if j < 283 then (if j < 214 then (if j < 210 then (if j < 208 then (if j = 207 then 0x803ff4b284c61c089959866083465965727 else 0) else (if j < 209 then (if j = 208 then 0x803ff52abfb0df27a95b7de0d3564c6d332 else 0) else (if j = 209 then 0x803ff4be8ddad68909348721531e5963727 else 0))) else (if j < 212 then (if j < 211 then (if j = 210 then 0x803ff526c4c41a8819397ee1c3264c6a733 else 0) else (if j = 211 then 0x803ff4f25fc85b49dd2184e1d2f2296b345 else 0)) else (if j < 213 then (if j = 212 then 0x803ff5aac1b05ed8850c7b21a33a2f6df50 else 0) else (if j = 213 then 0x803ff576aad614e94d0480a2d2f63a68b3c else 0)))) else (if j < 275 then (if j < 270 then (if j < 264 then (if j = 214 then 0x803ff67e8fba986919207ee2934e3466b43 else 0) else (if j = 264 then 0x803cbffce07a9ad3ba934fe958614eb9dd4 else 0)) else (if j < 274 then (if j = 270 then 0x80363ffd9a70ddc6413acea148517b565b9 else 0) else (if j = 274 then 0x803836f63663401e02ec9c24c360d9adeed else 0))) else (if j < 278 then (if j < 277 then (if j = 275 then 0x803405c62e6f001ea2ec9762c41d15a46d4 else 0) else (if j = 277 then 0x803557663765001e02ca9563c42909a36dc else 0)) else (if j < 280 then (if j = 278 then 0x803d6612384f001ef735a665b28083b5b28 else 0) else (if j = 280 then 0x80361686196f001e52e49a641390f5a4ef7 else 0))))) else (if j < 355 then (if j < 310 then (if j < 292 then (if j = 283 then 0x803ff83a673800ad9b22a6a712905eb7334 else 0) else (if j < 309 then (if j = 292 then 0x803ff67266c31ae99ce387dfa3ca505bb3a else 0) else (if j = 309 then 0x8037e64a4259c01e77169d6393a8d8a7b02 else 0))) else (if j < 337 then (if j < 311 then (if j = 310 then 0x803ff78a5e3d008e1b27aa26925c58b2356 else 0) else (if j = 311 then 0x803ff8c6065ec27ebe679ee312bcadadb57 else 0)) else (if j < 353 then (if j = 337 then 0x800014d1f5a564378a226062f77189d11a2 else 0) else (if j = 353 then 0x800c04665f91a67f60016ae197c5eab1d9f else 0)))) else (if j < 397 then (if j < 358 then (if j < 356 then (if j = 355 then 0x800a54d64e93aafdf0016962581debb0d8b else 0) else (if j = 356 then 0x8006751650942a3dd00166e267f5eeb498a else 0)) else (if j < 359 then (if j = 358 then 0x80044406718f2b5e600165e3680de4b956e else 0) else (if j = 359 then 0x800214164a95ad1e1801632217e9f0c0972 else 0))) else (if j < 439 then (if j < 420 then (if j = 397 then 0x80001426c820ec8a6a4d442a135a5ba7278 else 0) else (if j = 420 then 0x80001ad646ab96f431e08c66694248770e4 else 0)) else (if j < 510 then (if j = 439 then 0x8039e598eaaa1876b3d36617662a6440bff else 0) else (if j = 510 then 0x803ff5c14f8f2868366b6421b9668e242d4 else 0)))))) else (if j < 668 then (if j < 659 then (if j < 622 then (if j < 620 then (if j = 619 then 0x800019ae84636227ad81996877596a94d72 else 0) else (if j < 621 then (if j = 620 then 0x8000194674801c87d1869765e7cd7090d97 else 0) else (if j = 621 then 0x80001a166279e037d1439c2697a15e91592 else 0))) else (if j < 624 then (if j < 623 then (if j = 622 then 0x80001962506e61f86d6a992747815c96d88 else 0) else (if j = 623 then 0x80001922635ea4c7b9a997e8375d6e96d71 else 0)) else (if j < 627 then (if j = 624 then 0x8000193273711dd8a17e97e6e7816797586 else 0) else (if j = 627 then 0x8000198e49879bb8f9419a6507d15d939a6 else 0)))) else (if j < 664 then (if j < 661 then (if j < 660 then (if j = 659 then 0x800018be4570e198419e8065583985961bd else 0) else (if j = 660 then 0x800018ae8861e527659a80a5e7ed70951dd else 0)) else (if j < 662 then (if j = 661 then 0x8000186a656ea2e71dcf8265e80565955da else 0) else (if j = 662 then 0x8000194a45789e57adb68625c859788f5c1 else 0))) else (if j < 666 then (if j < 665 then (if j = 664 then 0x80001922656ca16759b384e5e8216f921d0 else 0) else (if j = 665 then 0x800019226a792187d55b83e4e86d838e5cb else 0)) else (if j < 667 then (if j = 666 then 0x800019127f781dd715b984a708496a8b9d1 else 0) else (if j = 667 then 0x800019329f6fa12679a585a68835658a9e5 else 0))))) else (if j < 768 then (if j < 723 then (if j < 714 then (if j < 710 then (if j = 668 then 0x8000185e8a7423c775757fe588497790dda else 0) else (if j = 710 then 0x803ff850d4a29dd9825578df5765d6f04bc else 0)) else (if j < 719 then (if j = 714 then 0x80347c34019633d55e0857df38f34b7953c else 0) else (if j = 719 then 0x8037d7ec01dcafe5663856df6a5f6a6ccfe else 0))) else (if j < 764 then (if j < 763 then (if j = 723 then 0x8030caf801b02e45da2961200927027515b else 0) else (if j = 763 then 0x803ff9d3ca14a3a88918be5af72d147d68e else 0)) else (if j < 765 then (if j = 764 then 0x8036bb27910062284d75aa9ae78d727c666 else 0) else (if j = 765 then 0x80313bab640064a79982a09c87a58e7de48 else 0)))) else (if j < 774 then (if j < 772 then (if j < 771 then (if j = 768 then 0x803ff7634a4d6189c125c31c56b50d7ce8f else 0) else (if j = 771 then 0x803ff5eb0757e30a1d6cc89cc67d187f26b else 0)) else (if j < 773 then (if j = 772 then 0x803ff88baf0ba2a9a171c5dbc7152078e71 else 0) else (if j = 773 then 0x803ff77f523e1ddab950c85bb68d2a79685 else 0))) else (if j < 776 then (if j < 775 then (if j = 774 then 0x803ff5a6fc659feb0549c9dcb641207aa83 else 0) else (if j = 775 then 0x803ff7cf563d6528b546c45ba6d11384668 else 0)) else (if j < 777 then (if j = 776 then 0x803ff92f73269e89e54cc499b6d9397da7e else 0) else (if j = 777 then 0x803ffa1fb919228914f2c259771d287ee80 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 201 oHint uHint (201+k)) 576 6 := by
  decide +kernel


theorem checked : Rows 201 202 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row201

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
