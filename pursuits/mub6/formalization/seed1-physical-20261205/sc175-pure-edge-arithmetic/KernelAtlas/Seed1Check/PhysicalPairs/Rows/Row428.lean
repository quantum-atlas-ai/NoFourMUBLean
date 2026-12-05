import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row428

private def oHint (j : Nat) : Nat := (if j < 687 then (if j = 676 then 0x9b74a489ebb193a503a78951dffd0517f4e else 0) else (if j = 687 then 0x97b1f3b5b6ce5645675e788f0ffd202e74c else 0))

private def uHint (j : Nat) : Nat := (if j < 620 then (if j < 495 then (if j < 488 then (if j < 466 then (if j < 452 then (if j = 449 then 0x803d6ffd3a66a2021e82f5a7a305fa66d5f else 0) else (if j = 452 then 0x803edffd23582b9415bafba57371de69167 else 0)) else (if j < 467 then (if j = 466 then 0x80001941fa532d138ea98c5aab39844ca93 else 0) else (if j < 487 then (if j = 467 then 0x80001951cd53ec647e9f8edb0b25794de8f else 0) else (if j = 487 then 0x80001971959421c6d9ef6b26f6d27370e00 else 0)))) else (if j < 491 then (if j < 489 then (if j = 488 then 0x800019e9f37e6006b5ef75e7564e67731f3 else 0) else (if j = 489 then 0x80001a95957d220765da70a6c6da5672e00 else 0)) else (if j < 493 then (if j = 491 then 0x800019fd867fa63719d56f2507366670e03 else 0) else (if j < 494 then (if j = 493 then 0x800019cdda6de0a7920e7525b6925076e07 else 0) else (if j = 494 then 0x800019815d84e5a6c6236ba4a7426470a17 else 0))))) else (if j < 575 then (if j < 537 then (if j < 499 then (if j = 495 then 0x8000187d8f8b2566da1a6b24671e7571e0e else 0) else (if j = 499 then 0x800018dd5a82e417ee286964074e5775620 else 0)) else (if j < 556 then (if j = 537 then 0x80001b0e009a108456b98f672a811840299 else 0) else (if j < 559 then (if j = 556 then 0x800018cdd699db2556888829f9954946a76 else 0) else (if j = 559 then 0x80001799f1a8daa56a8084aae9b14744a79 else 0)))) else (if j < 607 then (if j < 576 then (if j = 575 then 0x803ff549c1798f7bd71e4e7b26c2857f0e7 else 0) else (if j < 577 then (if j = 576 then 0x803ff53dc2858e3bdf0151b957069875cf7 else 0) else (if j = 577 then 0x803ff5f59674899cd34e4d78972e8f7e8ef else 0))) else (if j < 618 then (if j = 607 then 0x8000195e0055a4d5ee89572686826273a6c else 0) else (if j < 619 then (if j = 618 then 0x803ffb604289614d096a87f8d68ed518983 else 0) else (if j = 619 then 0x8035b8c637de1216b9687d16affd1958a20 else 0)))))) else (if j < 668 then (if j < 627 then (if j < 622 then (if j < 621 then (if j = 620 then 0x8036581a37e64e77a96d7d564ffd205961f else 0) else (if j = 621 then 0x8036589e2ae1d227713d7d55effd1c58e29 else 0)) else (if j < 624 then (if j = 622 then 0x803547b9eae253b8d13e7f55effd2257223 else 0) else (if j < 626 then (if j = 624 then 0x803537da04e5ce39095a7bd6bffd2f55220 else 0) else (if j = 626 then 0x803677fdf2e3d018a5657dd61ffd225961d else 0)))) else (if j < 647 then (if j < 629 then (if j = 627 then 0x8035e7bdf0ea0e59c52f7c160ffd3155628 else 0) else (if j = 629 then 0x8035073db7e7d03a5d4a7d966ffd355421d else 0)) else (if j < 658 then (if j = 647 then 0x803ff54d7c848cdcab275177579695738fe else 0) else (if j < 667 then (if j = 658 then 0x803f9595158603acc7ff54f386aaad8b4ee else 0) else (if j = 667 then 0x800019c1ad7a57290646aa609779767b210 else 0))))) else (if j < 767 then (if j < 714 then (if j < 670 then (if j = 668 then 0x800018a59b80da69be24a55f57b17181614 else 0) else (if j = 670 then 0x800019c9a48c9766c292af9e67217087e07 else 0)) else (if j < 762 then (if j = 714 then 0x8008afae5c006697997584b1f4de4a7d556 else 0) else (if j < 766 then (if j = 762 then 0x803ff3b6d393df37961c8f375315cd6fa08 else 0) else (if j = 766 then 0x8034373b736cd5d9e1377a7ff5da1448d6e else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x803497ab6674d979090378fff606064ad6e else 0) else (if j < 779 then (if j = 778 then 0x803437af56731768496b7bfff5da0e4c160 else 0) else (if j = 779 then 0x8034b743817795fa00f2783ff5de1648d73 else 0))) else (if j < 781 then (if j = 780 then 0x803467ef5180198749497a7ff5f6084d15f else 0) else (if j < 782 then (if j = 781 then 0x803458235f7a56c8a91977bff60a124856f else 0) else (if j = 782 then 0x8034886b58861907c0f5763ff6260b4996f else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 428 oHint uHint (428+k)) 352 3 := by
  decide +kernel


theorem checked : Rows 428 429 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row428

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
