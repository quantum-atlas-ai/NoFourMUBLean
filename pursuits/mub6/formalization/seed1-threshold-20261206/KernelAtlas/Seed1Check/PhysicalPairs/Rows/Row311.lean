import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row311

private def oHint (j : Nat) : Nat := (if j < 587 then (if j < 517 then (if j < 514 then (if j < 513 then (if j = 511 then 0xb32a4af5757c0afffd2fccd4670d84ab993 else 0) else (if j = 513 then 0xb36abaa1787c0f6ffcfacc92e76164aa1bc else 0)) else (if j < 515 then (if j = 514 then 0xb5eb7ab96a77128ffce5ce52876154ad5bd else 0) else (if j = 515 then 0xb6abdacd6576cf9ffd15d55357415cab59d else 0))) else (if j < 584 then (if j < 519 then (if j = 517 then 0xb6ab9ae965784e7ffd19d794c6dd4bad5a0 else 0) else (if j = 519 then 0xb72c4aa15875129ffd03d6d2f75153aa1a6 else 0)) else (if j < 585 then (if j = 584 then 0xa227898d938cca2ffd34bb553751dc8d5dd else 0) else (if j < 586 then (if j = 585 then 0xa9a939dd9084cf8ffcecbf93878d789f5f3 else 0) else (if j = 586 then 0xb029bab57684c8cffd3dcc14d6f58fa8597 else 0))))) else (if j < 592 then (if j < 590 then (if j < 589 then (if j = 587 then 0xad680afd618a801fb5c5c8179651f7a813e else 0) else (if j = 589 then 0xad69aa318a7f13effcafc15327714ca6608 else 0)) else (if j < 591 then (if j = 590 then 0xb02a2a657b80504ffce6cb94b6f956a5ddd else 0) else (if j = 591 then 0xb7ebeb814f7b49dffd46d795869954b9d69 else 0))) else (if j < 595 then (if j < 594 then (if j = 592 then 0xaf29da797f7d113ffcdbc414d7055ba89e7 else 0) else (if j = 594 then 0xb62baae16a77cf9ffd05cdd4372939b71a7 else 0)) else (if j < 596 then (if j = 595 then 0xb46b0a99737ad35ffcc6cdd3f70d2daf5dd else 0) else (if j < 598 then (if j = 596 then 0xb2aaaa997478d10ffcf2ccd486fd5ca75cc else 0) else (if j = 598 then 0xb9ed5af15170d31ffcfed593675926b9195 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 440 then (if j < 389 then (if j < 379 then (if j < 363 then (if j < 360 then (if j = 345 then 0x8000163e749f577ac94b8323ca3c6fc1daf else 0) else (if j = 360 then 0x803ff71aea57e09afd1c92d587e4cb9fb0f else 0)) else (if j < 366 then (if j = 363 then 0x803ff68ad15aa22b512097d697ecb99d305 else 0) else (if j = 366 then 0x803ff6d2e84c635af136911667c0e89232b else 0))) else (if j < 381 then (if j < 380 then (if j = 379 then 0x8000196539940fd7a3389655f758a1d5e71 else 0) else (if j = 380 then 0x800019616587513866fa9716b738dfc8664 else 0)) else (if j < 382 then (if j = 381 then 0x800019cd679490978ee896970790bfd5239 else 0) else (if j = 382 then 0x800019a57d8cd0f7f2dc94970774eecbe3e else 0)))) else (if j < 393 then (if j < 391 then (if j < 390 then (if j = 389 then 0x8000189d198d5018477a9594c7189acd6be else 0) else (if j = 390 then 0x800018bd447b12b92b2e965636c8f9bbea2 else 0)) else (if j < 392 then (if j = 391 then 0x8000191d54915057ff1d94960778acd027c else 0) else (if j = 392 then 0x800018111a8e11487b7a9494d72494cb2ce else 0))) else (if j < 395 then (if j < 394 then (if j = 393 then 0x800018c93585d2f8b32897166708c9c5a95 else 0) else (if j = 394 then 0x8000190d35861298633096d5f6f4f6bfe8d else 0)) else (if j < 396 then (if j = 395 then 0x800018f91d9790f7675e9394f76cabcea99 else 0) else (if j = 396 then 0x800018f166865148771593562734ebc4283 else 0))))) else (if j < 506 then (if j < 456 then (if j < 445 then (if j < 443 then (if j = 440 then 0x80001871398f233959e67ce3d95da0e005b else 0) else (if j = 443 then 0x803ff7f7e53cdaa4526c65f916d87c99244 else 0)) else (if j < 447 then (if j = 445 then 0x803ff837e63a59c44277657986cc6e9c246 else 0) else (if j = 447 then 0x803ff7cfe73699951a6d65b996e07a96a48 else 0))) else (if j < 503 then (if j < 457 then (if j = 456 then 0x803ff7b7fe3457553a81667a26d07894e4b else 0) else (if j = 457 then 0x803fb6ebff42998456906a39d6986397e59 else 0)) else (if j < 504 then (if j = 503 then 0x803ff81bf436d9649a6f67f8e6f47e99235 else 0) else (if j = 504 then 0x803fd7ebff3157d55270673956fc8b94238 else 0)))) else (if j < 631 then (if j < 574 then (if j < 569 then (if j = 506 then 0x803ff747ff42d9b3fe8969b856c88597245 else 0) else (if j = 569 then 0x803ffa49b95d9f550f036e6d275522fc08c else 0)) else (if j < 630 then (if j = 574 then 0x803ffa21f65761d422fb6d6af75564eb8b2 else 0) else (if j = 630 then 0x8000183a819a4a45d6fa916c199415c9164 else 0))) else (if j < 744 then (if j < 632 then (if j = 631 then 0x800018fa6d82d0b6c299956b895461b8d62 else 0) else (if j = 632 then 0x8000e6a67cac0388c2c581ec99ec01da94d else 0)) else (if j < 758 then (if j = 744 then 0x80001849157d6044f79d791729d180b65e7 else 0) else (if j = 758 then 0x800018a500822124bb897d1719e160b49fd else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 0 16 := by
  exact threshold_segment 311 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 16 16 := by
  exact threshold_segment 311 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 32 16 := by
  exact threshold_segment 311 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 48 16 := by
  exact threshold_segment 311 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 64 16 := by
  exact threshold_segment 311 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 80 16 := by
  exact threshold_segment 311 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 96 16 := by
  exact threshold_segment 311 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 112 16 := by
  exact threshold_segment 311 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 128 16 := by
  exact threshold_segment 311 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 144 16 := by
  exact threshold_segment 311 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 160 16 := by
  exact threshold_segment 311 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 176 16 := by
  exact threshold_segment 311 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 192 16 := by
  exact threshold_segment 311 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 208 16 := by
  exact threshold_segment 311 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 224 16 := by
  exact threshold_segment 311 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 240 16 := by
  exact threshold_segment 311 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 256 16 := by
  exact threshold_segment 311 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 272 16 := by
  exact threshold_segment 311 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 288 16 := by
  exact threshold_segment 311 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 304 16 := by
  exact threshold_segment 311 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 320 16 := by
  exact threshold_segment 311 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 336 16 := by
  exact threshold_segment 311 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 352 16 := by
  exact threshold_segment 311 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 368 16 := by
  exact threshold_segment 311 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 384 16 := by
  exact threshold_segment 311 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 400 16 := by
  exact threshold_segment 311 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 416 16 := by
  exact threshold_segment 311 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 432 16 := by
  exact threshold_segment 311 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 448 16 := by
  exact threshold_segment 311 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 311 oHint uHint (311+k)) 464 8 := by
  exact threshold_segment 311 oHint uHint 464 8 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 311 312 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row311

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
