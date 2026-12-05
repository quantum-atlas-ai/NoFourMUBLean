import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row646

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 687 then (if j < 679 then (if j < 673 then (if j < 663 then (if j = 662 then 0x800019cd7796d0981aaa9ed3e9257d94632 else 0) else (if j < 672 then (if j = 663 then 0x800019056f8f90c81eff9b9368fd6a9e23d else 0) else (if j = 672 then 0x8000110fb5759bca7dc163e498e34048193 else 0))) else (if j < 675 then (if j = 673 then 0x8000127790731f59e989652448af494c586 else 0) else (if j < 677 then (if j = 675 then 0x8000110b409b5efa4181622498d35e4dd6b else 0) else (if j = 677 then 0x8000122748889c09fdbe656328e32e4c5a5 else 0)))) else (if j < 683 then (if j < 681 then (if j = 679 then 0x80001286fa909eca0da665e348b74052583 else 0) else (if j < 682 then (if j = 681 then 0x800012aaaead1ea96da264e318cb4452184 else 0) else (if j = 682 then 0x800010ead1b91e2a219761e3a8ff5450173 else 0))) else (if j < 685 then (if j = 683 then 0x8000117ad6b71b89adbe62e309133a4d998 else 0) else (if j < 686 then (if j = 685 then 0x800012f65ab49df9a9c4662258d7345418f else 0) else (if j = 686 then 0x80001319e3d7a05919a463e2a8d7555596f else 0))))) else (if j < 753 then (if j < 743 then (if j < 717 then (if j = 687 then 0x8000119e51cf9df9b1b262a2a9234b5117c else 0) else (if j < 741 then (if j = 717 then 0x80001710d7d762a801dc69e1b88f4759d76 else 0) else (if j = 741 then 0x800019d62e952624698c9ea4898a1d5b152 else 0))) else (if j < 744 then (if j = 743 then 0x80001a424c9665448d52a3a4e97e245554b else 0) else (if j < 752 then (if j = 744 then 0x80001a722e89a573b9c9a124f966355893e else 0) else (if j = 752 then 0x800019364a85651601849c643972365795d else 0)))) else (if j < 759 then (if j < 754 then (if j = 753 then 0x800019526b8fa5d6251e9ee4697e2156d62 else 0) else (if j < 757 then (if j = 754 then 0x800018a67d8923e69d529ae4d97a2b57561 else 0) else (if j = 757 then 0x8000198a729523a555489f25598e1f56952 else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x800019d26b8222b569959ea5e9523154552 else 0) else (if j = 760 then 0x800018f2777524876d579c64295e4a52964 else 0)) else (if j < 766 then (if j = 761 then 0x8000195aa48f24b65ceaa06589762552d5a else 0) else (if j = 766 then 0x803ff8425d01c81f533e785d957c39f36da else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 646 oHint uHint (646+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 646 oHint uHint (646+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 646 oHint uHint (646+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 646 oHint uHint (646+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 646 oHint uHint (646+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 646 oHint uHint (646+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 646 oHint uHint (646+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 646 oHint uHint (646+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 646 oHint uHint (646+k)) 128 9 := by
  decide +kernel


theorem checked : Rows 646 647 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row646

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
