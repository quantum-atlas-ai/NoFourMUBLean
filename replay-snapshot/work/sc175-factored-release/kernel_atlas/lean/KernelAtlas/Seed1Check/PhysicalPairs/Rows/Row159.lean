import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row159

private def oHint (j : Nat) : Nat := (if j < 326 then (if j < 319 then (if j < 204 then (if j < 200 then (if j = 199 then 0x4f5c5a98736a643a52819321f9d225be401 else 0) else (if j < 201 then (if j = 200 then 0x4d9d1a585d64a37b36929a22898e11be401 else 0) else (if j = 201 then 0x4f9b5b28936262aa3680932109f630bd801 else 0))) else (if j < 205 then (if j = 204 then 0x4f9c5ae85a64235ade8b95a1a9d223be001 else 0) else (if j < 206 then (if j = 205 then 0x4d5c2b4489631fcb1e7299e129de1bbd401 else 0) else (if j = 206 then 0x4c9cead86e6a20fb426f9c2229aa0bbe401 else 0)))) else (if j < 322 then (if j < 320 then (if j = 319 then 0x9774b6e38336652a05294433c1a220ffd20 else 0) else (if j < 321 then (if j = 320 then 0x9b7667e7932768a6b1ae4273a0ea53ffd1f else 0) else (if j = 321 then 0x9434d8b3822527e5bddd4532311a56ffd1b else 0))) else (if j < 323 then (if j = 322 then 0x95b557bf8c34e20691fc4a3170b64cffd38 else 0) else (if j < 325 then (if j = 323 then 0x9474f7f77531253769ac42f1b13e41ffd3b else 0) else (if j = 325 then 0x9f78e763a82466e701d13ab2506e6fffd57 else 0))))) else (if j < 418 then (if j < 331 then (if j < 327 then (if j = 326 then 0x9d3717bbb728a5e661d43eb0b03e86ffd55 else 0) else (if j < 328 then (if j = 327 then 0x9435a6df983c5cc7de0f4baf508651ffd5e else 0) else (if j = 328 then 0x95f686eb8b3b1d38260445b080aa40ffd6b else 0))) else (if j < 416 then (if j = 331 then 0x96f6b767962da2e78ddb3eef50b268ffd6c else 0) else (if j < 417 then (if j = 416 then 0x9e7916efc826e33761e7412fc00e90ffd5e else 0) else (if j = 417 then 0x9df92663b3365e47c61a4530500666fc57f else 0)))) else (if j < 767 then (if j < 419 then (if j = 418 then 0x96f7661f98315eea5da64170b1524dffd45 else 0) else (if j < 766 then (if j = 419 then 0x9076165b833e59a94a114b6e80fa40ffd62 else 0) else (if j = 766 then 0xb36e4006b06fec590e9259e2bdeab207a29 else 0))) else (if j < 779 then (if j < 778 then (if j = 767 then 0xb3ede006ab6f2b79728d59e4ed8ea909e1c else 0) else (if j = 778 then 0xad6f6006a97f2c58ea635a61edeac8105fb else 0)) else (if j < 780 then (if j = 779 then 0xb3edc006ae6d6aa8eec05a65cda28c08e29 else 0) else (if j = 780 then 0xabae40069b826b48fa6f5be41d8aad161ed else 0))))))

private def uHint (j : Nat) : Nat := (if j < 489 then (if j < 332 then (if j < 297 then (if j < 294 then (if j < 292 then (if j = 272 then 0x8000552550a40bd853ff821187da5352756 else 0) else (if j < 293 then (if j = 292 then 0x803ffac19a6b11fc7dc89e9f067dc1d9cd2 else 0) else (if j = 293 then 0x80001a223c91e533cdaea32575c2216d9cf else 0))) else (if j < 295 then (if j = 294 then 0x80001a865d98aaa2216ba72695761b6a1d1 else 0) else (if j < 296 then (if j = 295 then 0x80001a2a4a9a6f329d23a8258522216a1eb else 0) else (if j = 296 then 0x80001a2264a3328188f7a7a6b4da206b1e7 else 0)))) else (if j < 301 then (if j < 298 then (if j = 297 then 0x80001a0e78a230327cd4a5e6b562196a1da else 0) else (if j < 299 then (if j = 298 then 0x800019da5c99e903b147a1a5f5b21e6d5d4 else 0) else (if j = 299 then 0x80001a0e6094a2842d97a126b5fa1f6d5ba else 0))) else (if j < 303 then (if j = 301 then 0x800019fa4f94e9c3117da1665566226f1d6 else 0) else (if j < 304 then (if j = 303 then 0x80001a3e4b8e28435992a426457a226cdd0 else 0) else (if j = 304 then 0x80001a1a7a98ec031912a4e7a56e1c6adc6 else 0))))) else (if j < 458 then (if j < 400 then (if j < 378 then (if j = 332 then 0x80001a0665936864193ca46675be206a1c8 else 0) else (if j < 399 then (if j = 378 then 0x800019a551896765ee3286d6e8768b7f5d0 else 0) else (if j = 399 then 0x800019f70751e8965d0da1d9f5022c6c2bd else 0))) else (if j < 401 then (if j = 400 then 0x8000194b27512c05a9119f5925223a6b2c1 else 0) else (if j < 415 then (if j = 401 then 0x80001a171e44e956d4f8a31a84e6286aabf else 0) else (if j = 415 then 0x803ffbbd598d1fe51646c761e4a1e99096e else 0)))) else (if j < 464 then (if j < 462 then (if j = 458 then 0x800019dd944f63d75aa59cd5d45dffa8e78 else 0) else (if j < 463 then (if j = 462 then 0x80001901bd50a0d6defd9ad5844de2aca93 else 0) else (if j = 463 then 0x80001859b85e1db72b159a568435c9ae69c else 0))) else (if j < 487 then (if j < 465 then (if j = 464 then 0x800018e9ac5761376ad09955f485e8a8a8e else 0) else (if j = 465 then 0x800018adaa5adea7330a9a559439d2abeab else 0)) else (if j < 488 then (if j = 487 then 0x803ff805c2f221477c8cab18318e6672343 else 0) else (if j = 488 then 0x803ff865fde1a3e6d47aac15f1fe7966b61 else 0)))))) else (if j < 501 then (if j < 495 then (if j < 492 then (if j < 490 then (if j = 489 then 0x803ff88db7e2a1482c86aa5811be566ef58 else 0) else (if j < 491 then (if j = 490 then 0x803ff81999e8e5882068b096a1ba676d34e else 0) else (if j = 491 then 0x803ff769f3d86557b496a59741ee5672f5b else 0))) else (if j < 493 then (if j = 492 then 0x803ff829fcce6366e8d8a796c21e686b35b else 0) else (if j < 494 then (if j = 493 then 0x803ff87db6d36577a8a6b155a1fe7066b59 else 0) else (if j = 494 then 0x803ff735b3dc63c78cf6a7d851aa5978f36 else 0)))) else (if j < 498 then (if j < 496 then (if j = 495 then 0x803ff6e1cbe1e69720ccaad6d1ce6d73f3a else 0) else (if j < 497 then (if j = 496 then 0x803ff7c99ce82456e4deb156e19a7b6f731 else 0) else (if j = 497 then 0x803ff78e00cc681698cdabd4c2467d68357 else 0))) else (if j < 499 then (if j = 498 then 0x803ff7a97ad42668ccbaabd781de4b74b46 else 0) else (if j < 500 then (if j = 499 then 0x803ff7b54ee1a4f868deb097e19e5d74b2b else 0) else (if j = 500 then 0x803ff655c7d0286794fda69711f2567ab39 else 0))))) else (if j < 548 then (if j < 509 then (if j < 502 then (if j = 501 then 0x803ff71997d369a7f4c6b05591fa6b6f741 else 0) else (if j < 508 then (if j = 502 then 0x803ff75d9acde737311fae5662027070f2e else 0) else (if j = 508 then 0x800018f9a7585ee7a2e49b161451daada8c else 0))) else (if j < 532 then (if j = 509 then 0x800019518d52e0b7c6d99b55145de5aa29c else 0) else (if j < 547 then (if j = 532 then 0x8000153a2ea4a9d8dd1e55a6a89a3eb0d1a else 0) else (if j = 547 then 0x80001709dca028081d5c5e25b87a1cae139 else 0)))) else (if j < 551 then (if j < 549 then (if j = 548 then 0x8000188573a0669765a968a4884e0eabd45 else 0) else (if j < 550 then (if j = 549 then 0x8000164dbcaca9c8554e5be6289e24b4113 else 0) else (if j = 550 then 0x8000162de6a2e718cd605c65e89623b0925 else 0))) else (if j < 758 then (if j < 671 then (if j = 551 then 0x8000178dd29e257875605ea5b88a0aaf53f else 0) else (if j = 671 then 0x803ff6d282bb70f418c5954dcaf19064ef8 else 0)) else (if j < 762 then (if j = 758 then 0x8000167a94a716562e41642c57e56a96df0 else 0) else (if j = 762 then 0x8000144b3d9ad46a5d6e672a6871628163c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 159 oHint uHint (159+k)) 608 16 := by
  decide +kernel


theorem checked : Rows 159 160 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row159

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
