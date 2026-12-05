import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row497

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 721 then (if j < 656 then (if j < 551 then (if j < 531 then (if j = 510 then 0x8000185962669c3ad6769d6e04fdb553a66 else 0) else (if j < 544 then (if j = 531 then 0x8000186ac38fd54a74f57a2f98fd388dd71 else 0) else (if j = 544 then 0x800018de3c8ed99a312f7cad78c5408fd87 else 0))) else (if j < 649 then (if j = 551 then 0x80001b828585cd397d5675b208694189584 else 0) else (if j < 655 then (if j = 649 then 0x800016f62a8e072eb1bb7ba9e86959941b8 else 0) else (if j = 655 then 0x800616c22897001f7de47aa8d8357e919be else 0)))) else (if j < 663 then (if j < 657 then (if j = 656 then 0x8005661e229f401f91ec78a8c84190921b0 else 0) else (if j < 662 then (if j = 657 then 0x8009c6c6089f001f8ddd7b67581d94905c7 else 0) else (if j = 662 then 0x8037a76992f311d5764c54665ffd6153d9b else 0))) else (if j < 669 then (if j = 663 then 0x8037c61999eed195b29f5965affd725118c else 0) else (if j < 710 then (if j = 669 then 0x8038063588f01554e69d56e65ffd6b5258c else 0) else (if j = 710 then 0x803fa271a9ad17c63bffbe99a9adeda607f else 0))))) else (if j < 733 then (if j < 730 then (if j < 722 then (if j = 721 then 0x80001aa24247e4e52660a062744a5065262 else 0) else (if j < 727 then (if j = 722 then 0x80001a5a574263b54e7ba122c4464762a6f else 0) else (if j = 727 then 0x80001a4e7f3a25756e549fa264525464e61 else 0))) else (if j < 731 then (if j = 730 then 0x80001d22f20327643639ae6183fe4d63a58 else 0) else (if j < 732 then (if j = 731 then 0x80031c8ada0065d5aa3ea6e154be4564a4d else 0) else (if j = 732 then 0x80001836436622d5d27596e444863c64e6e else 0)))) else (if j < 740 then (if j < 734 then (if j = 733 then 0x800019ce8c3e63259671a16314663d62e69 else 0) else (if j < 736 then (if j = 734 then 0x80001812695a6416325b96a3b49e4865a64 else 0) else (if j = 736 then 0x80001bdadd16e504e64baba2444e3c63255 else 0))) else (if j < 742 then (if j = 740 then 0x8000197ab83b6405f241a02324b23e65251 else 0) else (if j < 743 then (if j = 742 then 0x8037bee54f635895169bffe106a56367548 else 0) else (if j = 743 then 0x80381ec58f7e5765060fffe0766d7b63557 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 497 oHint uHint (497+k)) 272 14 := by
  decide +kernel


theorem checked : Rows 497 498 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row497

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
