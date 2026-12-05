import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row542

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x431780b9db9f36e5be7b8a2d99e9e0006a5 else 0) else (if j = 600 then 0x4817500601a2f4f5fa848cada9e5da08281 else 0)) else (if j < 602 then (if j = 601 then 0x4794b1a5a3a337256679822bba4e1500696 else 0) else (if j = 602 then 0x4b13e0d9d5aa38151e618728eaca0f00696 else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x5212317191af385572547ce7bb264700682 else 0) else (if j = 604 then 0x49d302d57ca2f81456887ea9bade11006a5 else 0)) else (if j < 606 then (if j = 605 then 0x4e522145a4adb7b50e728069bae23500678 else 0) else (if j < 607 then (if j = 606 then 0x4b5301bd82a8b7d4e6907fabaace1500682 else 0) else (if j = 607 then 0x564f134160ad38e45a5573a56bca6a00681 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 763 then (if j < 710 then (if j < 658 then (if j = 639 then 0x8039f6093366d9584bff7a0c1592247b3df else 0) else (if j = 658 then 0x800016a1b2a0893cee519719b9bd7458ec2 else 0)) else (if j < 711 then (if j = 710 then 0x803635b18d789736afff7d1265a2137af7b else 0) else (if j < 712 then (if j = 711 then 0x80001a4d6d9129169d7b56ed1842597b17d else 0) else (if j = 712 then 0x800018c163a169c74d70566bd82e5d7d58a else 0)))) else (if j < 768 then (if j < 764 then (if j = 763 then 0x80001b35ba762a568552512de8365b7dd7d else 0) else (if j < 765 then (if j = 764 then 0x80001d59c751a8b5d196572e087a477797f else 0) else (if j = 765 then 0x80001ce21244ab860962522da85e557c180 else 0))) else (if j < 769 then (if j = 768 then 0x8000192da99169f765464fecd8126181589 else 0) else (if j < 775 then (if j = 769 then 0x80001c0d7878e6061db35b6d6882467597e else 0) else (if j = 775 then 0x80001a25b48969363d7253ed084a5d7d979 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 542 oHint uHint (542+k)) 240 1 := by
  decide +kernel


theorem checked : Rows 542 543 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240))))

end Row542

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
