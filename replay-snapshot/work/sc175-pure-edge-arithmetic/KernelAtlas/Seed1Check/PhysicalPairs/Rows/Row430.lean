import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row430

private def oHint (j : Nat) : Nat := (if j = 474 then 0x3925768224e446dffc59513671d717d0ca6 else 0)

private def uHint (j : Nat) : Nat := (if j < 601 then (if j < 493 then (if j < 487 then (if j < 452 then (if j = 449 then 0x803e9ffd446822a23263fbe3331a047793d else 0) else (if j < 455 then (if j = 452 then 0x803f8fbd375a2c047190ffe0f385f27ad42 else 0) else (if j = 455 then 0x803dbffd55655992eec0fc23a32e0e73932 else 0))) else (if j < 489 then (if j < 488 then (if j = 487 then 0x800018f9a093e2c6f9ed6d6256968c885db else 0) else (if j = 488 then 0x8000197e007c2116cdf07862d61a7f8a1cc else 0)) else (if j < 491 then (if j = 489 then 0x80001a29a27be30785d7736226a2708a1d8 else 0) else (if j = 491 then 0x80001989937de76731d4726046f683889d9 else 0)))) else (if j < 537 then (if j < 495 then (if j < 494 then (if j = 493 then 0x80001961e96ba1a7ae0e786126526b8d9df else 0) else (if j = 494 then 0x800019096b83e6c6de226e9fe7028087df1 else 0)) else (if j < 499 then (if j = 495 then 0x800018019a8a2696f21a6ddfa6d692895e9 else 0) else (if j = 499 then 0x80001865678265180e276c9f66fa768c9f9 else 0))) else (if j < 576 then (if j < 575 then (if j = 537 then 0x80001aba1693d1f4e69697a0e945735ce60 else 0) else (if j = 575 then 0x803ff545e574cb9bf34350f665cab2a58a5 else 0)) else (if j < 577 then (if j = 576 then 0x803ff541e3810a8be32b53b4d602c39c8b6 else 0) else (if j = 577 then 0x803ff5e9ba70857cff735033b636baa44b1 else 0))))) else (if j < 647 then (if j < 620 then (if j < 605 then (if j < 603 then (if j = 601 then 0x800018ddfd5825a692665ae4d5ea8081a4a else 0) else (if j = 603 then 0x80001871fb52e51702875a63d60a6f82a60 else 0)) else (if j < 618 then (if j = 605 then 0x800018c6025ea7b5a6655c6575928d7fa4c else 0) else (if j = 618 then 0x803ffab069939eccfd707d35278a8d2c1a3 else 0))) else (if j < 626 then (if j < 621 then (if j = 620 then 0x8037f7f633f1cd0791638b0f7ffd59689df else 0) else (if j = 621 then 0x8037e87625ee10b755338b8f4ffd55679e8 else 0)) else (if j < 627 then (if j = 626 then 0x803827d5e9ef0ec8a15b8c4fcffd5b67dd9 else 0) else (if j = 627 then 0x80379791e5f5cd19bd25898ffffd68631e8 else 0)))) else (if j < 670 then (if j < 667 then (if j < 658 then (if j = 647 then 0x803ff5459d8088fcc35153f2a68ac19a4bd else 0) else (if j = 658 then 0x803ff52d3f85011d6bf352320666a59f0db else 0)) else (if j < 668 then (if j = 667 then 0x800019a5b37757299a2db19a475da28f9e3 else 0) else (if j = 668 then 0x80001899a27e9a4a4a08ad18d7999e955e9 else 0))) else (if j < 762 then (if j < 714 then (if j = 670 then 0x800019bda48b96676e7cb09bf79d728adff else 0) else (if j = 714 then 0x80072ffe28056717a576812f64ca4f8d14f else 0)) else (if j < 779 then (if j = 762 then 0x803ff3eaef9b9dd732049af4f311d47edbc else 0) else (if j = 779 then 0x8034e7339b78954998fd773ff5c6085914b else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 430 oHint uHint (430+k)) 352 1 := by
  decide +kernel


theorem checked : Rows 430 431 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row430

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
