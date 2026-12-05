import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row565

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 714 then (if j < 680 then (if j < 658 then (if j = 576 then 0x803ffa3db07c9646c2b67724654e2dcb531 else 0) else (if j < 678 then (if j = 658 then 0x803ff7fd267597bacecf7d64156236c1933 else 0) else (if j = 678 then 0x800018cfb82aaaa6ad1d5db4182a1e78d3c else 0))) else (if j < 684 then (if j = 680 then 0x8000178f5b46e65745745eb2384a1f7b146 else 0) else (if j < 713 then (if j = 684 then 0x80001a2ede39ea56d55f5c706836307d952 else 0) else (if j = 713 then 0x800018debc656866316e5b309866317c14d else 0)))) else (if j < 725 then (if j < 716 then (if j = 714 then 0x80001d4225396d85e9625aeef84a367dd63 else 0) else (if j < 721 then (if j = 716 then 0x80001732af7325c7c5705aee98363381965 else 0) else (if j = 721 then 0x80001c954a7faa95918958edc802438356c else 0))) else (if j < 727 then (if j = 725 then 0x800019798399aa26a96c54ac07de5a88979 else 0) else (if j < 730 then (if j = 727 then 0x80001aa190836aa6897054ac47e65a87d75 else 0) else (if j = 730 then 0x80001d799964ac15057b572d98264883568 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 565 oHint uHint (565+k)) 208 10 := by
  decide +kernel


theorem checked : Rows 565 566 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row565

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
