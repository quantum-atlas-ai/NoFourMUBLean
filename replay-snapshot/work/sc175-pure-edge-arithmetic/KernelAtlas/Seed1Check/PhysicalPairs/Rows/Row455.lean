import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row455

private def oHint (j : Nat) : Nat := (if j < 729 then (if j < 725 then (if j < 722 then (if j = 720 then 0x56af504bff73d7c96e545bda4ba3a67c470 else 0) else (if j < 724 then (if j = 722 then 0x562af083ff72982a3a105fdbcb5f448f071 else 0) else (if j = 724 then 0x5b73318bff5997e89aa162984b5bf25d8b6 else 0))) else (if j < 727 then (if j < 726 then (if j = 725 then 0x58ad22a3ff5bd958ae3367db5b5b55710c1 else 0) else (if j = 726 then 0x5c70a35bff42171872a46dd92ad7cb598d4 else 0)) else (if j < 728 then (if j = 727 then 0x59e8d2ebff5a5a2949f26a1cfb02fa84cc0 else 0) else (if j = 728 then 0x5a2af2ebff599859620c691acb17447a0c3 else 0)))) else (if j < 735 then (if j < 733 then (if j < 732 then (if j = 729 then 0x5c2c13d3ff4157e9224d6eda4aaf6b700d0 else 0) else (if j = 732 then 0x59ef02b3ff4b58892a626a994b0b946b8c1 else 0)) else (if j < 734 then (if j = 733 then 0x5a2a030fff4ad989be166b5bcad328824b7 else 0) else (if j = 734 then 0x59ac64e3ff3699a86e45735acadb51678e8 else 0))) else (if j < 738 then (if j < 737 then (if j = 735 then 0x5aac1557ff2ed9e8c62c76190ac35566101 else 0) else (if j = 737 then 0x5d32062fff1997d7aeb57f55ca8fdd3c53b else 0)) else (if j < 739 then (if j = 738 then 0x5bef775fff031877eaab82973a5bb445d27 else 0) else (if j = 739 then 0x5a69c5e3ff349a38460b751b4acf216b4fc else 0)))))

private def uHint (j : Nat) : Nat := (if j < 598 then (if j < 515 then (if j < 497 then (if j = 488 then 0x80376723ff66d784f9de717ab6455e5d22c else 0) else (if j < 510 then (if j = 497 then 0x8036573bff631884c5e573b9467d6a6160f else 0) else (if j = 510 then 0x8000161d56829e3eed7f532726be8071e4a else 0))) else (if j < 517 then (if j < 516 then (if j = 515 then 0x80001b15b357e7760e2fb65a1685815670a else 0) else (if j = 516 then 0x8000199deb522c58bd75b49b06b15b50b31 else 0)) else (if j < 519 then (if j = 517 then 0x80001ab5a65c2d57419ab999c68d715271f else 0) else (if j = 519 then 0x80001c098f586184bec5b7d91651a2596f6 else 0)))) else (if j < 623 then (if j < 621 then (if j < 619 then (if j = 598 then 0x80001b3d8956e176629cb319e66d9459f00 else 0) else (if j = 619 then 0x800019667354308461d67aea155954862b1 else 0)) else (if j < 622 then (if j = 621 then 0x800019ba67606f5469ad7e69655158852b0 else 0) else (if j = 622 then 0x800018a63056b0a5b1e478e875bd47902a1 else 0))) else (if j < 670 then (if j < 628 then (if j = 623 then 0x8000186e314d3415060b75e8d59550926a0 else 0) else (if j = 628 then 0x800018a5e74b75a5edf9746805b55298691 else 0)) else (if j < 671 then (if j = 670 then 0x80001a25d66c2aa7297c9516759e4f6aae6 else 0) else (if j = 671 then 0x800018f9e249f8b731619554b55e686331c else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 455 oHint uHint (455+k)) 320 8 := by
  decide +kernel


theorem checked : Rows 455 456 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row455

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
