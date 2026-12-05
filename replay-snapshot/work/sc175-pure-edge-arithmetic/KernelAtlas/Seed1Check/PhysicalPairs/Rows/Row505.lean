import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row505

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 560 then (if j < 542 then (if j < 533 then (if j < 520 then (if j = 512 then 0x8001f602768fceaffcdd6fa788fd719a5c4 else 0) else (if j < 521 then (if j = 520 then 0x800017dee884d50aa91a6f2c08e5679319e else 0) else (if j = 521 then 0x800017f69888580a813070aa88d569961a6 else 0))) else (if j < 539 then (if j < 538 then (if j = 533 then 0x800015265d6da3f9adfb671d18a9d895e44 else 0) else (if j = 538 then 0x80001899db5765292605885615fe699a22f else 0)) else (if j < 541 then (if j = 539 then 0x80001889c86ae5c8a1e589d755d66597e2b else 0) else (if j = 541 then 0x8000183d9860a629422385d756225199e35 else 0)))) else (if j < 556 then (if j < 554 then (if j = 542 then 0x800017d5f566e7f8b9ca881725a28197a29 else 0) else (if j < 555 then (if j = 554 then 0x8000187a47536419a5a18ad5657e8b9de1f else 0) else (if j = 555 then 0x800018267863a40921658c16353a989be1b else 0))) else (if j < 558 then (if j < 557 then (if j = 556 then 0x800017f1f952a7f9b1d3871655aa859b624 else 0) else (if j = 557 then 0x800017c2205de3994de9859685e26f9b631 else 0)) else (if j < 559 then (if j = 558 then 0x8000177e3f6b66a8c995889735628f99223 else 0) else (if j = 559 then 0x80001706145fe6f985d8839735b27d9b22d else 0))))) else (if j < 593 then (if j < 585 then (if j < 561 then (if j = 560 then 0x800017b66951e649fd7b8895f53aa09ea1b else 0) else (if j < 575 then (if j = 561 then 0x80001826085ba539a9c2881695a2769de24 else 0) else (if j = 575 then 0x803ff7918588518cee23ab912712d94ae7c else 0))) else (if j < 588 then (if j < 586 then (if j = 585 then 0x8008752a689cce4ffcf46e6638c9a7989bf else 0) else (if j = 586 then 0x8008b5f66698ce2ffcd57225d8b994981ce else 0)) else (if j < 589 then (if j = 588 then 0x800ad5fa5c92cd2ffd0575e578898f951df else 0) else (if j = 589 then 0x8000158e65a7ccafe0d26567994598a0d9d else 0)))) else (if j < 658 then (if j < 599 then (if j = 593 then 0x8009b632449c0c1ffcfa73a658b58d94dd3 else 0) else (if j < 602 then (if j = 599 then 0x80001a5e747e1319cd616f6c084576915b4 else 0) else (if j = 602 then 0x80001a26737c139939956fabc839888d5b7 else 0))) else (if j < 671 then (if j < 670 then (if j = 658 then 0x803db5b12e92869ffeb0a6d5373ecb49a5d else 0) else (if j = 670 then 0x803ff4a611ad1d43af51b816498a239ecbf else 0)) else (if j < 679 then (if j = 671 then 0x803ff2f9eda1e5052b34bc54a9b9ffa94bb else 0) else (if j = 679 then 0x803d2ff801a265e75d5f9bc60ba289a494c else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 505 oHint uHint (505+k)) 272 6 := by
  decide +kernel


theorem checked : Rows 505 506 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row505

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
