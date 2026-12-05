import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row474

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x68b2596c8d60e4dffd55dc1d88a4ccb64e6 else 0) else (if j = 609 then 0x66b0d9b46a66638ffd64db5de854eeaf0f2 else 0)) else (if j < 611 then (if j = 610 then 0x68b2f9b0ae65e24ffd36e1dbf8c8bdbe0cf else 0) else (if j < 612 then (if j = 611 then 0x677259b49865a24ffd4de0dbf880daba4d8 else 0) else (if j = 612 then 0x65f3ba287862243ffd3fe05c4860c6c34cb else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x66343ab8a668213ffd02e65be864a4c80c5 else 0) else (if j < 615 then (if j = 614 then 0x64b35aa0a96d1f7ffd0de89af828c7c3ccc else 0) else (if j = 615 then 0x64728a14c0711f6ffd0ae91b4864ceb98d8 else 0))) else (if j < 617 then (if j = 616 then 0x64f23a009269635ffd20e21d3830cfb40f5 else 0) else (if j < 618 then (if j = 617 then 0x62b219b48d69a21ffd4ce75cd884ddaf4d8 else 0) else (if j = 618 then 0x5a36fbf8ac77d89f9510ffdbd7b88ccac99 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 752 then (if j < 742 then (if j < 710 then (if j = 672 then 0x803ff599f7b5d3e9ae27b96207ba3f8a0a6 else 0) else (if j < 741 then (if j = 710 then 0x803ff63b069dcba5bace822f74c2876b198 else 0) else (if j = 741 then 0x8000192d41a39ad7725c959e7b2534a2538 else 0))) else (if j < 743 then (if j = 742 then 0x8000196120999a17a296971e5b1135a512e else 0) else (if j < 744 then (if j = 743 then 0x800019a96ea21817ea23999f0ae13d9e935 else 0) else (if j = 744 then 0x80001995459a19d7068f979e9b09379f53d else 0)))) else (if j < 757 then (if j < 754 then (if j = 752 then 0x800018e56b9e5a981a33955efad145a3932 else 0) else (if j < 755 then (if j = 754 then 0x80001881c59d1938a9ea93a02a795f9f535 else 0) else (if j = 755 then 0x8000195d759a56b8c22f985f3ac94ba3d1e else 0))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x8000193daea1171839ff965fdab5539d931 else 0) else (if j = 758 then 0x80001991509d9727a67996decb253ea1128 else 0)) else (if j < 761 then (if j = 759 then 0x80001965b39696783225989fda65619ad37 else 0) else (if j = 761 then 0x800018f9f59b5848e5a39660da19689ad3f else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 474 oHint uHint (474+k)) 304 5 := by
  decide +kernel


theorem checked : Rows 474 475 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row474

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
