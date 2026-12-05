import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row580

private def oHint (j : Nat) : Nat := (if j = 634 then 0x8670358537dae9a7818b8ba5364c63617ff else 0)

private def uHint (j : Nat) : Nat := (if j < 677 then (if j < 631 then (if j < 612 then (if j < 603 then (if j = 601 then 0x8000185e108bda397daf76e3d89118ac1fa else 0) else (if j < 606 then (if j = 603 then 0x8000179e078c993969fa71a4a89132ab5ea else 0) else (if j = 606 then 0x80001836119ad85905b7742408cd14aa200 else 0))) else (if j < 613 then (if j = 612 then 0x800015d2358654abba07622607d4e6a2ab1 else 0) else (if j < 614 then (if j = 613 then 0x80001626799690ea260b636668491595a92 else 0) else (if j = 614 then 0x800016ca778c8faa5a12612678251896e9b else 0)))) else (if j < 672 then (if j < 662 then (if j = 631 then 0x8000184e1241deea764a55e5954f3a891a3 else 0) else (if j < 663 then (if j = 662 then 0x800019bd5f939167fecf9d9658510aa7a6a else 0) else (if j = 663 then 0x800018e5588c11c80f2299963824fab2e69 else 0))) else (if j < 673 then (if j = 672 then 0x800011e3b26b5a8a59d66ce3e7967d47a93 else 0) else (if j < 675 then (if j = 673 then 0x800013837a6b1e899d9d6d23a7769e4a66f else 0) else (if j = 675 then 0x800011e740911dea05946a64278aab4aa62 else 0))))) else (if j < 741 then (if j < 683 then (if j < 679 then (if j = 677 then 0x8000132b2f80db19b9d46e6297a6784ae94 else 0) else (if j < 682 then (if j = 679 then 0x80001382eb871dd9cdbc6e62d782934ee6f else 0) else (if j = 682 then 0x800011a6d7ae9d09f1aa6aa357baa14c267 else 0))) else (if j < 686 then (if j = 683 then 0x8000123ed0ae9a997dd16c22a7d6854a687 else 0) else (if j < 687 then (if j = 686 then 0x800013b9f0cd5f68e1b46ca2a7aab54f250 else 0) else (if j = 687 then 0x8000122a60c51cb991c46be277e6984c26e else 0)))) else (if j < 753 then (if j < 743 then (if j = 741 then 0x800019b22899e6b461819e2548d97c6add4 else 0) else (if j < 744 then (if j = 743 then 0x80001a1e489aa5f49142a32578cd82655cf else 0) else (if j = 744 then 0x80001a5a258ee5f399c4a0a578b19966dc4 else 0))) else (if j < 761 then (if j < 757 then (if j = 753 then 0x80001922709426663d049f2528d97b685dd else 0) else (if j = 757 then 0x800019527598a43571369ee5e8e180675d0 else 0)) else (if j < 777 then (if j = 761 then 0x80001922ae9265468ccca0a618d57e64dd4 else 0) else (if j = 777 then 0x800017f68a7ba2f599fe9b9bb6331b2a28a else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 580 oHint uHint (580+k)) 192 11 := by
  decide +kernel


theorem checked : Rows 580 581 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row580

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
