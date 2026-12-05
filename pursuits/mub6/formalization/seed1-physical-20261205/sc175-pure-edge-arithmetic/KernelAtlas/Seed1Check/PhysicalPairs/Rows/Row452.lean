import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row452

private def oHint (j : Nat) : Nat := (if j = 724 then 0x61ad23176e5e98a95a84641aea3bb69ec01 else 0)

private def uHint (j : Nat) : Nat := (if j < 623 then (if j < 517 then (if j < 510 then (if j = 466 then 0x80001842505a2ea37a6976e305d30c6d5c1 else 0) else (if j < 515 then (if j = 510 then 0x800015613c79607f55b656a475eb1c8b199 else 0) else (if j = 515 then 0x80001bb59c5965f53669b79705c68e67215 else 0))) else (if j < 598 then (if j < 519 then (if j = 517 then 0x80001b3d8b5dac1695cebb1665d67b61237 else 0) else (if j = 519 then 0x80001c9580591fc412f8b8967592b36c1f1 else 0)) else (if j < 619 then (if j = 598 then 0x80001be56e595f85aed2b4d705ba9d6920f else 0) else (if j = 619 then 0x800019aa7a582f53f1d7862924e5ee75e58 else 0)))) else (if j < 678 then (if j < 670 then (if j = 623 then 0x800018ce3e5172e4820580e84521db80a55 else 0) else (if j < 671 then (if j = 670 then 0x80001a25d169acc73d649b14950ebb6d69a else 0) else (if j = 671 then 0x800018d5d647bb0759519c9214bef3642c1 else 0))) else (if j < 682 then (if j < 681 then (if j = 678 then 0x8000174f264067b645f0a51af5ce9c34adf else 0) else (if j = 681 then 0x800014eab787a476121aa259b62aa5332e1 else 0)) else (if j < 685 then (if j = 682 then 0x8000131ed9902347021b9f5ab662a531ed4 else 0) else (if j = 685 then 0x8000151242966306a63ba199768e9530ae9 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 452 oHint uHint (452+k)) 320 11 := by
  decide +kernel


theorem checked : Rows 452 453 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row452

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
