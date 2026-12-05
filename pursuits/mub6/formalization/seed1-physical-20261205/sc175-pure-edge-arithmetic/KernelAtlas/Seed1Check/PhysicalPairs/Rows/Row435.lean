import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row435

private def oHint (j : Nat) : Nat := (if j = 683 then 0xa431740a18be56a4476b814c0ffd2d3a319 else 0)

private def uHint (j : Nat) : Nat := (if j < 601 then (if j < 494 then (if j < 488 then (if j < 452 then (if j = 449 then 0x803c9f995b6ba3b2ae2affda3401c882991 else 0) else (if j < 487 then (if j = 452 then 0x803cdf195a5f6c451157ffd80499b88559a else 0) else (if j = 487 then 0x800018a18a8fe3c761ff6adaf75a7193e15 else 0))) else (if j < 491 then (if j < 489 then (if j = 488 then 0x80001925ec7762273203769b56e66195a07 else 0) else (if j = 489 then 0x800019d18b77e427e1eb70dac76e5595a12 else 0)) else (if j < 493 then (if j = 491 then 0x8000193d7d79285791e96f18f7c26993e13 else 0) else (if j = 493 then 0x80001909d466e2d806227619e71a4f98a18 else 0)))) else (if j < 537 then (if j < 495 then (if j = 494 then 0x800018bd537ee7f746346b18b7ca6893629 else 0) else (if j < 499 then (if j = 495 then 0x800017b58584e7975a2d6a98879a7a94a21 else 0) else (if j = 499 then 0x8000180d517de6386a3a68d857ba5d97e31 else 0))) else (if j < 576 then (if j < 575 then (if j = 537 then 0x80001af2249390c4b29b99dba9e14064a97 else 0) else (if j = 575 then 0x803ff571e6700bcc33364eebd65e82b990f else 0)) else (if j < 577 then (if j = 576 then 0x803ff575e77c4b2c031a51aa669695b0d1d else 0) else (if j = 577 then 0x803ff60dba6c459d4b634da9b6d68db6917 else 0))))) else (if j < 626 then (if j < 618 then (if j < 603 then (if j = 601 then 0x8000188a0554e4c6f67756df7682508ee84 else 0) else (if j < 605 then (if j = 603 then 0x8000181e014f64575e98561ed69e3f8f298 else 0) else (if j = 605 then 0x8000187a075b66c60a76591ff62a5c8ce86 else 0))) else (if j < 621 then (if j < 620 then (if j = 618 then 0x803ffb24798e1facc959857216a2a938d9e else 0) else (if j = 620 then 0x803627d637ea4f776968834ebffd4d6be08 else 0)) else (if j < 624 then (if j = 621 then 0x8036185a2ae693072d3a83ceaffd496b20e else 0) else (if j = 624 then 0x8035378e07ea8f28b558810f7ffd5b67e08 else 0)))) else (if j < 658 then (if j < 629 then (if j < 627 then (if j = 626 then 0x803647c5f4e791285960848f2ffd4e6aa02 else 0) else (if j = 627 then 0x8035e785f1ee4f79612e820f6ffd5c66e0c else 0)) else (if j < 647 then (if j = 629 then 0x803516fdbcec5129f949830fdffd5f65a02 else 0) else (if j = 647 then 0x803ff5719e7bc96cfb4150e8872a96ad522 else 0))) else (if j < 670 then (if j < 667 then (if j = 658 then 0x803ff5154284023defc74eedb69e9fa7d05 else 0) else (if j = 667 then 0x800019a19178170a5621b50f08e9599be3a else 0)) else (if j < 762 then (if j = 670 then 0x800019e1728f54e85277b55598bd428fa23 else 0) else (if j = 762 then 0x803ff3fee2a1def6ddf6a76ce3f97689603 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 435 oHint uHint (435+k)) 336 12 := by
  decide +kernel


theorem checked : Rows 435 436 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row435

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
