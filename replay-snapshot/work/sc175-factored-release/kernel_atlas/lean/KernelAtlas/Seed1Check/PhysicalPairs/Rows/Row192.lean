import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row192

private def oHint (j : Nat) : Nat := (if j < 755 then (if j < 744 then (if j < 742 then (if j = 741 then 0x551547875f8597a2ee7b6c66031d357fbff else 0) else (if j < 743 then (if j = 742 then 0x5bd3f7ab368497d29eb062667355467f7ff else 0) else (if j = 743 then 0x5813f7935e8a5802ba6d686652f93983fff else 0))) else (if j < 753 then (if j < 752 then (if j = 744 then 0x579437eb4a8397423eaf6765c33d457f3ff else 0) else (if j = 752 then 0x5ad43703598a58e3366965e773253180fff else 0)) else (if j < 754 then (if j = 753 then 0x5a9406cb768e9a23822265a793112a83fff else 0) else (if j = 754 then 0x5cd396137a925923ca3c65e902ed28813ff else 0)))) else (if j < 759 then (if j < 757 then (if j < 756 then (if j = 755 then 0x621286ff3e9117e2fe885d68a3114181fff else 0) else (if j = 756 then 0x6092a66f589099332a75616992f52f80bff else 0)) else (if j < 758 then (if j = 757 then 0x5913e6db728f57733e5c6ae7f2c12c823ff else 0) else (if j = 758 then 0x59941793468795b2c2b368e6f301417dfff else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x5c52f73b4f8ad6d2ca9e66e862d533813ff else 0) else (if j = 760 then 0x61d2965b6a925aa39a2f5d6913253283bff else 0)) else (if j < 762 then (if j = 761 then 0x5e52b63b8f965ad3b5f7632922dd28853ff else 0) else (if j = 762 then 0x661195af829659043a235a2ab2f13383bff else 0)))))

private def uHint (j : Nat) : Nat := (if j < 440 then (if j < 281 then (if j < 255 then (if j < 245 then (if j < 242 then (if j < 202 then (if j = 195 then 0x803ff402c3c596d98d54736772b9d87d345 else 0) else (if j = 202 then 0x803ff4329fe44f7a6d3176e81285db7a740 else 0)) else (if j < 244 then (if j = 242 then 0x80001eb08262e2c57eb6a159a5a6736c650 else 0) else (if j = 244 then 0x80001c18f96ce38676789d5985d26b6ee57 else 0))) else (if j < 250 then (if j < 246 then (if j = 245 then 0x80001f2cc24de116269ea0d7960e7071248 else 0) else (if j = 246 then 0x80001c5949566276f2649b17a62e6e72e55 else 0)) else (if j < 252 then (if j = 250 then 0x80001cc91254e387b2429f16d63e697464d else 0) else (if j < 254 then (if j = 252 then 0x80001d8c9260a5273266a25815e66e6fe4e else 0) else (if j = 254 then 0x80001f641f58a4e67ab3a15895a67e6ba5a else 0))))) else (if j < 267 then (if j < 261 then (if j < 259 then (if j = 255 then 0x80001f64654da596f271a256d6027971a49 else 0) else (if j = 259 then 0x80001e64d959e4752a919e1835c67e70652 else 0)) else (if j < 266 then (if j = 261 then 0x80001f40e045a2f6666ea01646427773e43 else 0) else (if j = 266 then 0x803ff5aeedaf18d955086ca7e2f1c77bb63 else 0))) else (if j < 269 then (if j < 268 then (if j = 267 then 0x803ff57ad7aa183951496ba992adae83758 else 0) else (if j = 268 then 0x803ff4e2c5cc133a19196fa99271b880f56 else 0)) else (if j < 271 then (if j = 269 then 0x803ff602a0b9d3ca49297328c2d5bb78f58 else 0) else (if j < 279 then (if j = 271 then 0x803ff45e8cb9986a555a73e8b289ac83b4f else 0) else (if j = 279 then 0x80001531a7a4e32666ab65a19845dbb8d85 else 0)))))) else (if j < 291 then (if j < 286 then (if j < 284 then (if j < 283 then (if j = 281 then 0x8000153d46a5a118de895e9f7815dec7d91 else 0) else (if j = 283 then 0x80001685ce8f1ff65eb969e09821ebb4192 else 0)) else (if j < 285 then (if j = 284 then 0x80001561b0a5ea55f64166e22861dab597c else 0) else (if j = 285 then 0x80001691bc9eaac4fa3d68e0f859e3b1192 else 0))) else (if j < 288 then (if j < 287 then (if j = 286 then 0x803ff366b6f1913b0cd573e8723dc880b53 else 0) else (if j = 287 then 0x803ff48663d7915b353a76e96251b080f4a else 0)) else (if j < 289 then (if j = 288 then 0x803ff3f2b6d9169a74e27566d2a1d17a75d else 0) else (if j < 290 then (if j = 289 then 0x803ff4ea84f40d1b50cd7867f285ce77b53 else 0) else (if j = 290 then 0x803ff61286cc911b34e472e9f2759f7db65 else 0))))) else (if j < 313 then (if j < 310 then (if j < 292 then (if j = 291 then 0x800016d99692a3866e946720582df2b3598 else 0) else (if j = 292 then 0x803b9ffd847095587145eadfd8d99e349ab else 0)) else (if j < 312 then (if j = 310 then 0x80001585fa99e5a736196aa26865ddb316f else 0) else (if j = 312 then 0x80001535cca5e7772e0e66626885d8b6d6e else 0))) else (if j < 318 then (if j < 315 then (if j = 313 then 0x8008a496798f63bfbc016aa0b82600b017f else 0) else (if j = 315 then 0x800d446e8d8ae0fffc266e611819fea858d else 0)) else (if j < 402 then (if j = 318 then 0x800404467092a87ebc016921e8ae05ae952 else 0) else (if j < 415 then (if j = 402 then 0x8036b4e17e9659d6c7a6645795ba2c57bff else 0) else (if j = 415 then 0x800015de6253a6995e145067d5066f9a62a else 0))))))) else (if j < 615 then (if j < 516 then (if j < 482 then (if j < 479 then (if j < 478 then (if j = 440 then 0x803ff671b3d0d9849aaea22031e98ec6e56 else 0) else (if j = 478 then 0x8036e5d55593db367799619795d2265a3ff else 0)) else (if j < 481 then (if j = 479 then 0x803645415f92985773aa6597b5d22555fff else 0) else (if j = 481 then 0x803745a53aa498f677a1625845ba1e5a3ff else 0))) else (if j < 484 then (if j < 483 then (if j = 482 then 0x8036f620ff931c1743a163d7f5d6155abff else 0) else (if j = 483 then 0x8036f57d727a1c57b79c64d696122f557ff else 0)) else (if j < 485 then (if j = 484 then 0x8036a5d13c84da07eba7651736062455bff else 0) else (if j < 511 then (if j = 485 then 0x803724f931971b4763ad669805be1a57fff else 0) else (if j = 511 then 0x800017b589931c0692da7e98f8621f53af1 else 0))))) else (if j < 594 then (if j < 586 then (if j < 584 then (if j = 516 then 0x800017f96d869fc5bf0f7e18e8262352705 else 0) else (if j = 584 then 0x800015997cae8c9d4e427b19086e25532f3 else 0)) else (if j < 592 then (if j = 586 then 0x800017397098da38de837f19986a2150aec else 0) else (if j = 592 then 0x800016a130a5d5088b1c7997b86a1c5331c else 0))) else (if j < 610 then (if j < 609 then (if j = 594 then 0x8000172d2895d5c7238e7857c7f22351b3f else 0) else (if j = 609 then 0x800019aa1670e11869939a62e8ad9a7fda2 else 0)) else (if j < 611 then (if j = 610 then 0x800018de5b86d9e7a5c994e188f9a57adc2 else 0) else (if j < 612 then (if j = 611 then 0x8000194a4d791c3821b097a258c1a27e1ad else 0) else (if j = 612 then 0x800018be338dd918e19e9420d8f59c7f9c9 else 0)))))) else (if j < 643 then (if j < 638 then (if j < 636 then (if j < 616 then (if j = 615 then 0x800019f6728459b7199b98e208c19d79dc1 else 0) else (if j = 616 then 0x800019c63b7ede68256898e2e8b58d7e9b6 else 0)) else (if j < 637 then (if j = 636 then 0x800018ae8b7823b6858e7d2598759487de5 else 0) else (if j = 637 then 0x8000191e72832086fd757ee558c9a084dce else 0))) else (if j < 640 then (if j < 639 then (if j = 638 then 0x80001902a56ba7e7551b78e43865c0891e1 else 0) else (if j = 639 then 0x800018768a67293799457763e849bc8f5dd else 0)) else (if j < 641 then (if j = 640 then 0x800019666174a2f849347aa408b5cc8a1b9 else 0) else (if j < 642 then (if j = 641 then 0x800018724d7a6367bd887aa47899b08d1c6 else 0) else (if j = 642 then 0x8000190a5d7adee6a9de80a688818b871d1 else 0))))) else (if j < 711 then (if j < 645 then (if j < 644 then (if j = 643 then 0x8000191233831ec7bda27ea508d5ac889b6 else 0) else (if j = 644 then 0x8000197e4e845a9695f5846708bd8682dc2 else 0)) else (if j < 707 then (if j = 645 then 0x8000197e8b70e1669d987f65e86d98865dd else 0) else (if j < 708 then (if j = 707 then 0x800018328585e07615cb7e26d89d7e84de5 else 0) else (if j = 708 then 0x80001902548d5966ddea816708ed8b821be else 0)))) else (if j < 751 then (if j < 712 then (if j = 711 then 0x8037a68d5e807a6695af57d7d7abff67598 else 0) else (if j = 712 then 0x8037e4fd3797fcc6fd9d58d85747ff675a4 else 0)) else (if j < 763 then (if j = 751 then 0x80323dc4017af0658e34605b794f536657f else 0) else (if j < 775 then (if j = 763 then 0x803727d5f2553936a58754d7a823ff62d9e else 0) else (if j = 775 then 0x80376699c470b9a655a3579747dbff649a3 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 192 oHint uHint (192+k)) 576 15 := by
  decide +kernel


theorem checked : Rows 192 193 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row192

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
