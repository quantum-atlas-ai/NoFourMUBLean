import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row503

private def oHint (j : Nat) : Nat := (if j < 598 then (if j = 519 then 0x51175b51574dacc007d79f5234770545708 else 0) else (if j = 598 then 0x51973bd9344aeac017ff9bd254bb0245307 else 0))

private def uHint (j : Nat) : Nat := (if j < 588 then (if j < 557 then (if j < 542 then (if j < 540 then (if j < 539 then (if j = 538 then 0x800018b5ed5725d90de69713b47ab799e2c else 0) else (if j = 539 then 0x800018a1da6ae6b885c39914e44eb298627 else 0)) else (if j < 541 then (if j = 540 then 0x8000186e306aa5685d9a9a14441ac898624 else 0) else (if j = 541 then 0x80001859ab6066c92a05945504a29d99a31 else 0))) else (if j < 555 then (if j < 554 then (if j = 542 then 0x800017f60a6768a895a99714e412cf97625 else 0) else (if j = 554 then 0x8000189e5b5324d9917e9a52f3eadb9de1d else 0)) else (if j < 556 then (if j = 555 then 0x800018468d63a4d909409bd3b39ae89c218 else 0) else (if j = 556 then 0x8000181e0e52688995b296143416d49aa21 else 0)))) else (if j < 561 then (if j < 559 then (if j < 558 then (if j = 557 then 0x800017da355da42935cc94942456bc9b22e else 0) else (if j = 558 then 0x8000179e546ba768a57397d4f3cade98e1f else 0)) else (if j < 560 then (if j = 559 then 0x8000172a2a5fe76965ba92951422cb9a22a else 0) else (if j = 560 then 0x800017e67f51a6c9e1599713d3a6ef9de18 else 0))) else (if j < 584 then (if j < 575 then (if j = 561 then 0x8000184a1c5b25c995a097544412c49da21 else 0) else (if j = 575 then 0x803ff7958f90911cda07bb8fb55b294aa71 else 0)) else (if j < 585 then (if j = 584 then 0x801035c63c9bcadffd337fe2c7c9d28f1e6 else 0) else (if j < 586 then (if j = 585 then 0x8007253a5e9b4dcffd097de3b7e9ba989cd else 0) else (if j = 586 then 0x8007a6065c96ce0ffce5812367e1a5985dc else 0)))))) else (if j < 763 then (if j < 671 then (if j < 658 then (if j < 599 then (if j = 588 then 0x800a060a53910ceffd1683e327c19f959eb else 0) else (if j = 599 then 0x80001a9a657ad369ad6f7fea77459b8d1b5 else 0)) else (if j < 670 then (if j = 658 then 0x803de5b9309984bffeafa6d5b69ef649652 else 0) else (if j = 670 then 0x803ff4a204b59d33db34b85249761babcd9 else 0))) else (if j < 711 then (if j < 679 then (if j = 671 then 0x803ff2f9e7a8e5b53f0dbcd07989fdb60d8 else 0) else (if j = 679 then 0x803ebf7001aae667854bb00049e6cbaa96b else 0)) else (if j < 712 then (if j = 711 then 0x800018e9e064e7059e779bdde3f6916ba75 else 0) else (if j = 712 then 0x80001715968528d67263901f344e8b6da71 else 0)))) else (if j < 771 then (if j < 765 then (if j < 764 then (if j = 763 then 0x80001ae27d3025f53a5ba65ce4068c6a669 else 0) else (if j = 764 then 0x80019cbadd006534ca6bb05c541a7968267 else 0)) else (if j < 769 then (if j = 765 then 0x8006fceadb0065e4fe4aa99ce4ce666c64e else 0) else (if j = 769 then 0x80001aa23640e495228aa71d13da8468a7b else 0))) else (if j < 775 then (if j < 772 then (if j = 771 then 0x800017ae006ba6d6226e975ee42a856ba74 else 0) else (if j = 772 then 0x800019c672386545d671a25d942a8368e70 else 0)) else (if j < 776 then (if j = 775 then 0x800019a2444de684fe73a19dd3ce8b6ba73 else 0) else (if j < 778 then (if j = 776 then 0x80001a3a6f3f22b5a270a6de045e6769666 else 0) else (if j = 778 then 0x8037dee59a6f5774b24cffd876ed9e6e16d else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 503 oHint uHint (503+k)) 272 8 := by
  decide +kernel


theorem checked : Rows 503 504 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row503

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
