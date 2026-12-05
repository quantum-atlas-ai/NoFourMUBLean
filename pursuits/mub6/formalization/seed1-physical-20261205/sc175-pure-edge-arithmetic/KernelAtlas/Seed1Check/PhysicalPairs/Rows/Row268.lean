import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row268

private def oHint (j : Nat) : Nat := (if j < 722 then (if j < 503 then (if j < 447 then (if j < 445 then (if j < 444 then (if j = 443 then 0x68d30aee1d9dc6eb058bb6e0e006249828e else 0) else (if j = 444 then 0x6ad30b6626a304eaf571b620e006229b687 else 0)) else (if j < 446 then (if j = 445 then 0x6cd2eb8622a0439ac59ab7a040062d9a683 else 0) else (if j = 446 then 0x6d526c11e79c452b5983b52010061da0688 else 0))) else (if j < 456 then (if j < 448 then (if j = 447 then 0x6e925b8616a3859af16fb6a03006299de7e else 0) else (if j = 448 then 0x70923c3203a1847afd6cb420100621a2a80 else 0)) else (if j < 457 then (if j = 456 then 0x73121c6207a3021ad984b5df80062ea2677 else 0) else (if j = 457 then 0x72125bde21a1842a8186b75f90062f9fa79 else 0)))) else (if j < 662 then (if j < 505 then (if j < 504 then (if j = 503 then 0x6d51fbd1ca95878ba995b71f80061e9fa8b else 0) else (if j = 504 then 0x71d19c3dd29b460b6d81b61f200623a427d else 0)) else (if j < 506 then (if j = 505 then 0x7191cbfde79ac72b297db69f300623a2e80 else 0) else (if j = 506 then 0x71921b920e9cc66aad93b9df0006339de7a else 0))) else (if j < 669 then (if j < 663 then (if j = 662 then 0x5ace191974f54212bfa9ffd272830514ae4 else 0) else (if j = 663 then 0x654dd8356ae742d327fffc90b2731d1e2d2 else 0)) else (if j < 720 then (if j = 669 then 0x63cda81554ed47222bfffa5162b7091dad6 else 0) else (if j < 721 then (if j = 720 then 0x8677f8c5de763a2668c9ffe6d642b83a06a else 0) else (if j = 721 then 0x85f6f97daa80379680ceffe425c2c93d495 else 0)))))) else (if j < 732 then (if j < 727 then (if j < 725 then (if j < 724 then (if j = 722 then 0x87f58941a47a37d678f6ffe405cacf3f487 else 0) else (if j = 724 then 0x80ba084a29697cf6809cffeaf652a733c4e else 0)) else (if j < 726 then (if j = 725 then 0x7efa47ea4a6dbba6d884ffea05d6d02f865 else 0) else (if j = 726 then 0x7bb9d77a70637bc7188dffeb464ec32845d else 0))) else (if j < 729 then (if j < 728 then (if j = 727 then 0x803858623669b956f8a7ffe6c592ec31885 else 0) else (if j = 728 then 0x7db688e6037337e70ca5ffe655aab93809e else 0)) else (if j < 730 then (if j = 729 then 0x7d3698263468f8974cafffe765dec73188c else 0) else (if j < 731 then (if j = 730 then 0x8235ba59d866b77680d3ffe35516e93c8af else 0) else (if j = 731 then 0x7df569c25149778750beffe4252af832cb7 else 0))))) else (if j < 736 then (if j < 734 then (if j < 733 then (if j = 732 then 0x8077280a146c7af6ecbbffe8b5bec237c6d else 0) else (if j = 733 then 0x82758849fd6db88710dcffe5b57adc3a489 else 0)) else (if j < 735 then (if j = 734 then 0x7b3827427b627ac7848dffe9d56ee32d477 else 0) else (if j = 735 then 0x79f56822376b38679897ffe78526c5378a3 else 0))) else (if j < 738 then (if j < 737 then (if j = 736 then 0x7df538e2375db7d74cbbffe504eaec388ac else 0) else (if j = 737 then 0x73b7b7d283607a77b462ffeb9592b32b88a else 0)) else (if j < 739 then (if j = 738 then 0x76767722a15939480c8affe9c56adc29490 else 0) else (if j < 740 then (if j = 739 then 0x7437d81eac5c78e7c44dffe9553eda294a5 else 0) else (if j = 740 then 0x77b5f752b555f8f82876ffe824aafa2e8a7 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 382 then (if j < 357 then (if j < 353 then (if j < 331 then (if j = 327 then 0x800016623d9d18da758f7964e985b490578 else 0) else (if j < 351 then (if j = 331 then 0x800017e25791167a5173786529659595989 else 0) else (if j = 351 then 0x8035755b8f65eb0b1c019433e4a9f9549f7 else 0))) else (if j < 355 then (if j = 353 then 0x803fb4d3ff5ef3d8140498bc3325ec45e09 else 0) else (if j < 356 then (if j = 355 then 0x803ff54bc46ea3774d1f8e3ce2e9f644634 else 0) else (if j = 356 then 0x803ff6d3a55bacb4b5398afbe361ec47a31 else 0)))) else (if j < 374 then (if j < 358 then (if j = 357 then 0x803ff6f39071961342bb80bba335f94b252 else 0) else (if j < 359 then (if j = 358 then 0x803ff563d45b64275947893c536df448225 else 0) else (if j = 359 then 0x803ff6a3685767a3a62b8a3b9339f246a44 else 0))) else (if j < 379 then (if j = 374 then 0x803ff6d3835c24925e7584faa389f04d23d else 0) else (if j < 381 then (if j = 379 then 0x8037e9360aea4cf575d43d642ffd01795e7 else 0) else (if j = 381 then 0x803889d64ae5d014c97739e46ffcf27c9f4 else 0))))) else (if j < 416 then (if j < 395 then (if j < 383 then (if j = 382 then 0x803939b652e0cd96654e3e23effcf078200 else 0) else (if j < 391 then (if j = 383 then 0x803909928cd7d205d91f3fa3dffce579e00 else 0) else (if j = 391 then 0x8038a8da2fe38f1551ca3de3fffcfd799ea else 0))) else (if j < 396 then (if j = 395 then 0x803898ade3ec8ee526093a64bffd0078dea else 0) else (if j < 415 then (if j = 396 then 0x8038b8a63adf4cb6d5a442e39ffcfa749f4 else 0) else (if j = 415 then 0x803ff8413a6ff95a4ccd492228a2de46699 else 0)))) else (if j < 536 then (if j < 425 then (if j = 416 then 0x800016b65d92182991cd79653969b091d77 else 0) else (if j < 429 then (if j = 425 then 0x80001599fb7f2a28d1d27cd628f27a74624 else 0) else (if j = 429 then 0x800014a9c382ead92e158194f9067871e2c else 0))) else (if j < 677 then (if j = 536 then 0x803ff50e2b97f076c97a6b6026fb555b1d0 else 0) else (if j < 719 then (if j = 677 then 0x800015ca0fcb556666694127cc69207ae5b else 0) else (if j = 719 then 0x80001bac6af0953346d93d28cdb0e676252 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 268 oHint uHint (268+k)) 512 3 := by
  decide +kernel


theorem checked : Rows 268 269 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row268

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
