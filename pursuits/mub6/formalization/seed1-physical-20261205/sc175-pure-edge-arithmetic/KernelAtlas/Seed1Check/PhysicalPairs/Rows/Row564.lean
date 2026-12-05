import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row564

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 714 then (if j < 678 then (if j < 670 then (if j < 658 then (if j = 576 then 0x803ffa71a38497067a9b78a113862fd71a2 else 0) else (if j = 658 then 0x803ff8111f7a194acea78021148231cb96f else 0)) else (if j < 671 then (if j = 670 then 0x8038f725a078d904a3ff761155522c75fc1 else 0) else (if j = 671 then 0x803bd5e59261a1f553ff790ec52225773eb else 0))) else (if j < 684 then (if j < 680 then (if j = 678 then 0x800018cba12e2ac6e51753b2a756387ed7f else 0) else (if j = 680 then 0x800017a34249e6676d725630d7723580d88 else 0)) else (if j < 713 then (if j = 684 then 0x80001a36bf3eaa66fd5c542f075e4882d94 else 0) else (if j = 713 then 0x800018faa0682866556d536f17864781992 else 0)))) else (if j < 727 then (if j < 721 then (if j < 716 then (if j = 714 then 0x80001d2a083fad661961532d778a4d8319e else 0) else (if j = 716 then 0x8000174a9a7465f7e96c53ad676e48865a0 else 0)) else (if j < 725 then (if j = 721 then 0x80001c394a822aa5e17f51ac374a5a89d9f else 0) else (if j = 725 then 0x80001921889aea56f1614e6a972a708e9a8 else 0))) else (if j < 764 then (if j < 730 then (if j = 727 then 0x80001a3d9385eab6d5664e6ad736708d9a6 else 0) else (if j = 730 then 0x80001d019968abf56172506bf76e5e8999c else 0)) else (if j < 765 then (if j = 764 then 0x8030cdeb04005a07521099277349969725a else 0) else (if j = 765 then 0x802dfe3edd005e16c6019865e4319f9164a else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 564 oHint uHint (564+k)) 208 11 := by
  decide +kernel


theorem checked : Rows 564 565 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row564

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
