import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row592

private def oHint (j : Nat) : Nat := (if j = 749 then 0x5ade37378325e2177e1d79de48b521ffce1 else 0)

private def uHint (j : Nat) : Nat := (if j < 634 then (if j < 627 then (if j < 625 then (if j = 624 then 0x8000159e388f8e9cca094124893c4fe926f else 0) else (if j = 625 then 0x800015320f8a91bd0e1b43a3c90c58eea5f else 0)) else (if j < 629 then (if j = 627 then 0x8000159a2898cdcd1dea3fa4098041ede69 else 0) else (if j < 633 then (if j = 629 then 0x800054f203934ede02053c63e94423ffe5d else 0) else (if j = 633 then 0x80001207997a1a39c9e04fe53a19db971af else 0)))) else (if j < 690 then (if j < 689 then (if j = 634 then 0x8000130bcd5e9a3969ee516509fddf965b2 else 0) else (if j = 689 then 0x800013178c7b9939d5b34ee4ca09da981bc else 0)) else (if j < 691 then (if j = 690 then 0x800011a3689459da15b84da4ba35e098daf else 0) else (if j < 692 then (if j = 691 then 0x800011a7cc729929f9e94ce4ba41d89e1a0 else 0) else (if j = 692 then 0x8000125b7090568a71b14b63ca49bfa1dbf else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 592 oHint uHint (592+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 592 oHint uHint (592+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 592 oHint uHint (592+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 592 oHint uHint (592+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 592 oHint uHint (592+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 592 oHint uHint (592+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 592 oHint uHint (592+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 592 oHint uHint (592+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 592 oHint uHint (592+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 592 oHint uHint (592+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 592 oHint uHint (592+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 592 oHint uHint (592+k)) 176 15 := by
  decide +kernel


theorem checked : Rows 592 593 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row592

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
