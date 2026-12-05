import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row519

private def oHint (j : Nat) : Nat := (if j < 639 then (if j < 638 then (if j = 636 then 0x717542071a3f3ff8d12643fab532b45b9d3 else 0) else (if j = 638 then 0x71f5522eef3e3ff8f141413af592755f9f2 else 0)) else (if j < 750 then (if j = 639 then 0x6f35f1cf04387ff9354a43fa657284609e5 else 0) else (if j = 750 then 0x489eba43a0006176a216a99e375545c254d else 0)))

private def uHint (j : Nat) : Nat := (if j < 552 then (if j < 547 then (if j < 543 then (if j = 523 then 0x803ffa02894821d5be4f722445c1e9ac5ea else 0) else (if j < 544 then (if j = 543 then 0x800017fe168bdbe9d18c91a1c8796891dd2 else 0) else (if j = 544 then 0x8000171a129cdeea7d2a8fe138ad679f59e else 0))) else (if j < 550 then (if j < 549 then (if j = 547 then 0x80001876549797a8a9909062b8a958899eb else 0) else (if j = 549 then 0x8000170632a7da58f18e906268d1548ade6 else 0)) else (if j < 551 then (if j = 550 then 0x80001716699d54f9b9a491a2a8ad67875e0 else 0) else (if j = 551 then 0x8000193e7c9850694180926278b15d889e5 else 0)))) else (if j < 629 then (if j < 553 then (if j = 552 then 0x800019b1f3885818edc68ce218856b921d7 else 0) else (if j < 624 then (if j = 553 then 0x800019eded96132889ee876298c57492dca else 0) else (if j = 624 then 0x800015ce4883d1bbde256c25379106996af else 0))) else (if j < 705 then (if j < 703 then (if j = 629 then 0x8000152e0287529d3e196a24c764eea72aa else 0) else (if j = 703 then 0x800016b94dc25a58c6278660484564273d6 else 0)) else (if j < 731 then (if j = 705 then 0x80017ae89daf98f79e768d9f680144257ff else 0) else (if j = 731 then 0x80001832835266562e32ac9d15e2231438f else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 519 oHint uHint (519+k)) 256 8 := by
  decide +kernel


theorem checked : Rows 519 520 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row519

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
