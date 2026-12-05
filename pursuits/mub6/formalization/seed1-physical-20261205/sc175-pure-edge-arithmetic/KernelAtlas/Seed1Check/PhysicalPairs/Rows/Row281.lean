import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row281

private def oHint (j : Nat) : Nat := (if j < 586 then (if j < 513 then (if j < 509 then (if j = 460 then 0x8e317640d4a613effdc17888fd95baad1bd else 0) else (if j < 511 then (if j = 509 then 0x89b155d8b6a8136ffdf8744add358eb2ddf else 0) else (if j = 511 then 0xbfeb4bf590710aaffd05cdd0a6f999bd574 else 0))) else (if j < 584 then (if j < 517 then (if j = 513 then 0xc1ebebc9926e8e3ffce0cf8f97317ac297a else 0) else (if j = 517 then 0xc22cbbc9866cce5ffcf0d911b6b95fbf579 else 0)) else (if j < 585 then (if j = 584 then 0xada87a9da18408fffd19bd513765f0a01b2 else 0) else (if j = 585 then 0xb8ea9b499e780d9ffcd7c2cf977597bb19e else 0)))) else (if j < 590 then (if j < 587 then (if j = 586 then 0xbc2aabb99079889ffd12ccd0a709a6b9578 else 0) else (if j < 588 then (if j = 587 then 0xb6a87ba9858280affd7cc71266ae08aa963 else 0) else (if j = 588 then 0xc82c5d516770c40ffd42d5d0469d8ad1d2e else 0))) else (if j < 595 then (if j < 591 then (if j = 590 then 0xbc6b8b7993754f6ffcc4cdd136e970bd19b else 0) else (if j = 591 then 0xc2acac5179704a6ffd0bd61196a170c5563 else 0)) else (if j < 709 then (if j = 595 then 0xc2ac6bc9906d122ffca8d0d096e14ac998e else 0) else (if j = 709 then 0x488f814d1fc455d847ff4c920e592559f9d else 0)))))

private def uHint (j : Nat) : Nat := (if j < 531 then (if j < 395 then (if j < 360 then (if j < 288 then (if j < 287 then (if j = 286 then 0x803ffd4d7874a8f3d5e152533a64ebef645 else 0) else (if j = 287 then 0x803ffbe56879abc445ee52556accfee6e18 else 0)) else (if j < 289 then (if j = 288 then 0x803ffd49826869d449de54935aa4d9f1635 else 0) else (if j < 290 then (if j = 289 then 0x803ffcb98e76697459bf4ed3faad0aea62c else 0) else (if j = 290 then 0x803ffc9987776ba465a551553af902e6e11 else 0)))) else (if j < 365 then (if j < 363 then (if j = 360 then 0x803ff782ee4f9d8b593d928889c5c974f17 else 0) else (if j = 363 then 0x803ff70ad0519f4ba144978999c9b372f0e else 0)) else (if j < 366 then (if j = 365 then 0x803ff7aab34d5dfb8d669508b9edbe77f00 else 0) else (if j < 376 then (if j = 366 then 0x803ff72eec44609b355a9009d995dc68338 else 0) else (if j = 376 then 0x803ff7e2994b610b854993cab9b9bb782f4 else 0))))) else (if j < 457 then (if j < 445 then (if j < 443 then (if j = 395 then 0x80001879139791670f939203c90dc195b18 else 0) else (if j = 443 then 0x803ff817aa31dbe4ae946229b8d91f59b22 else 0)) else (if j < 447 then (if j = 445 then 0x803ff863ab315a74a29b62a9c8d52059b20 else 0) else (if j < 456 then (if j = 447 then 0x803ff7dfb92c5a258291626a88d52656f19 else 0) else (if j = 456 then 0x803ff7bbc82c5755bea8646a78c92e50727 else 0)))) else (if j < 504 then (if j < 503 then (if j = 457 then 0x803ff6cfd03a99f4b2bb676a58990e5473b else 0) else (if j = 503 then 0x803ff837a4295b4522a16467b9212551f3f else 0)) else (if j < 505 then (if j = 504 then 0x803ff7efc12518e5da9f64692905334eb2f else 0) else (if j < 506 then (if j = 505 then 0x803ff6a3d3371a6502b568e938c11a4df4a else 0) else (if j = 506 then 0x803ff73fc6369b3462b865a958b11657f34 else 0)))))) else (if j < 621 then (if j < 548 then (if j < 533 then (if j < 532 then (if j = 531 then 0x803ff25db8f16a57d1568b913e7f071bdaa else 0) else (if j = 532 then 0x803ff35954f1ab87199387924e570925d86 else 0)) else (if j < 535 then (if j = 533 then 0x803ff27584f4eb379d738a91be6b141ada2 else 0) else (if j < 544 then (if j = 535 then 0x803ff3b164ecaaa709938311eea2ee2a596 else 0) else (if j = 544 then 0x803ff3b12df22bf785808654ede71a1f187 else 0)))) else (if j < 550 then (if j < 549 then (if j = 548 then 0x803ff5f4c2ecead5adf47993fe36e23f968 else 0) else (if j = 549 then 0x803ff44d0feaaba6c5c882d3ae22fa30d72 else 0)) else (if j < 619 then (if j = 550 then 0x803ff3dd24f2ab86e5ab82929e7b0328987 else 0) else (if j < 620 then (if j = 619 then 0x8000190ac389515436c59d5cdb14d982a20 else 0) else (if j = 620 then 0x8000189eba9b0cb4c6c4989d9b58ae8b21c else 0))))) else (if j < 626 then (if j < 623 then (if j < 622 then (if j = 621 then 0x8000192a949710f4b2989d5ddb24d67f619 else 0) else (if j = 622 then 0x800018b28a9591c58680979e7aeced85a03 else 0)) else (if j < 624 then (if j = 623 then 0x800018feb78a12e46ea89bdd0af4ed82218 else 0) else (if j < 625 then (if j = 624 then 0x8000185eac97cdb596aa975dfb08cf8de03 else 0) else (if j = 625 then 0x800018729d988f95aa8c955dfb00de8c204 else 0)))) else (if j < 630 then (if j < 627 then (if j = 626 then 0x800018ea8a9f8e654a8e995e8b34c685e0f else 0) else (if j < 629 then (if j = 627 then 0x8000188e7aa24df60281971efb18d08a1fb else 0) else (if j = 629 then 0x8000184a7c9e0f565a76941f0adce98d5f0 else 0))) else (if j < 744 then (if j = 630 then 0x800018ea5d98d0e556ac9924ba0504831c6 else 0) else (if j < 758 then (if j = 744 then 0x800018e91185df442b9b818b9b324e81a2d else 0) else (if j = 758 then 0x8000195cfc89a033ef83854b0b4e407ba47 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 281 oHint uHint (281+k)) 496 6 := by
  decide +kernel


theorem checked : Rows 281 282 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row281

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
