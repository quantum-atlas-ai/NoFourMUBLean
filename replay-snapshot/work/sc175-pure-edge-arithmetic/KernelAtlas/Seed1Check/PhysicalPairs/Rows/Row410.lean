import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row410

private def oHint (j : Nat) : Nat := (if j < 664 then (if j < 660 then (if j < 607 then (if j = 454 then 0x34cf3297ff606087260b1a2a3343f4a05a3 else 0) else (if j < 659 then (if j = 607 then 0x30180ffcb35130b0bed789fe161f8a2e008 else 0) else (if j = 659 then 0xf2e52ffdbb1d12deb0f1ef8ce6e8f5ff8de else 0))) else (if j < 662 then (if j < 661 then (if j = 660 then 0xf4e5fffdea07951f20dbf58aa784c5f9110 else 0) else (if j = 661 then 0xf8a60ffd9e1a523eb922f64b076cc6fe4f5 else 0)) else (if j < 663 then (if j = 662 then 0xf7e4fffdbe1f4edf0112fecc96a511fb8a9 else 0) else (if j = 663 then 0xee643ffd9d2c503dc538ea8de7293bf70ab else 0)))) else (if j < 668 then (if j < 666 then (if j < 665 then (if j = 664 then 0xf825aff1cf1090af2918ffcbe710d6fa4d9 else 0) else (if j = 665 then 0xf6a75f91ee1d512fa4b6ffcb3684f8f94e7 else 0)) else (if j < 667 then (if j = 666 then 0xf1268ffde4210f6e9cf6f60c170d2ef44bc else 0) else (if j = 667 then 0xf4e79fce0110d06f38efffca974ceff08ed else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0xf7285ffde91a93bf5896f5495724e8fe506 else 0) else (if j = 669 then 0xf5a69ffd942a4f7e1542f48bf74d10f90bc else 0)) else (if j < 671 then (if j = 670 then 0xf1294f0590364c1db1a5ffcd56e0f1f00d6 else 0) else (if j = 671 then 0xff28bef9872354de4d49ffc6d7bcaffc51e else 0)))))

private def uHint (j : Nat) : Nat := (if j < 474 then (if j < 466 then (if j < 437 then (if j < 433 then (if j < 431 then (if j = 428 then 0x80001a86904de4b83d3aa725035e68ad919 else 0) else (if j = 431 then 0x80001a7e315aa498b94ca2e403867fad919 else 0)) else (if j < 436 then (if j = 433 then 0x80001ada5940e369695da2e4038264b5917 else 0) else (if j = 436 then 0x80001ab9fc72e0282d78a423f3d681a551b else 0))) else (if j < 439 then (if j < 438 then (if j = 437 then 0x80001aa20b6b9ee9415ca123b3b67cab124 else 0) else (if j = 438 then 0x80001b5d7e849e38a184a1a2d4069ea3913 else 0)) else (if j < 440 then (if j = 439 then 0x80001abdd56c2008b59aa0a324127da951d else 0) else (if j = 440 then 0x80001a16065ca059e5848fa084aa7cad15e else 0)))) else (if j < 470 then (if j < 468 then (if j < 467 then (if j = 466 then 0x80001702628be497a1818fa9692a3f5f51e else 0) else (if j = 467 then 0x800016fa2f8823f8b18e8f69591a3f5fd20 else 0)) else (if j < 469 then (if j = 468 then 0x80001716319425389d4690a9796a385bd1d else 0) else (if j = 469 then 0x8000176a5393e1b82964912909462960529 else 0))) else (if j < 472 then (if j < 471 then (if j = 470 then 0x800016566e856238b59f8daaa8fa3e62510 else 0) else (if j = 471 then 0x8000161a8792a298a95c8deb792a3360d06 else 0)) else (if j < 473 then (if j = 472 then 0x800016de2f91e2b9b541902a993e315d917 else 0) else (if j = 473 then 0x800015824c89a5f9a16f8ceb792a515c8fc else 0))))) else (if j < 758 then (if j < 753 then (if j < 476 then (if j < 475 then (if j = 474 then 0x80001642609b635981158f2b796a2c5d906 else 0) else (if j = 475 then 0x800014ea788da449ad718bec592e43604ee else 0)) else (if j < 520 then (if j = 476 then 0x800016524d8fe2b8d9858c69c9563762115 else 0) else (if j = 520 then 0x80001283bd93953bb1208419c85566a125e else 0))) else (if j < 756 then (if j < 754 then (if j = 753 then 0x80001862798b1946f9f19ae89709e7591f7 else 0) else (if j = 754 then 0x8000177e9f8b9687aa039829a755d155a02 else 0)) else (if j < 757 then (if j = 756 then 0x80001812937d56975a3499298701dc55e08 else 0) else (if j = 757 then 0x800018ae978f956662109a6926fdea54203 else 0)))) else (if j < 766 then (if j < 761 then (if j < 759 then (if j = 758 then 0x8000195e64861645a25f9b27c6a9f557213 else 0) else (if j = 759 then 0x8000192a8882d5660a4997e876ddf353a19 else 0)) else (if j < 762 then (if j = 761 then 0x8000184aad8c969739d79a69e711e6545f4 else 0) else (if j = 762 then 0x800017a6b2855448220593e967b5d650212 else 0))) else (if j < 781 then (if j < 767 then (if j = 766 then 0x8000172e527d1d0965c397a5768e4f6f593 else 0) else (if j = 767 then 0x80001736328861f9117a9964e66e5478d72 else 0)) else (if j < 782 then (if j = 781 then 0x800017c62789df38c19c9b64a6be497257e else 0) else (if j = 782 then 0x800017920196a31879709c6416ce4a78d63 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 410 oHint uHint (410+k)) 368 5 := by
  decide +kernel


theorem checked : Rows 410 411 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row410

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
