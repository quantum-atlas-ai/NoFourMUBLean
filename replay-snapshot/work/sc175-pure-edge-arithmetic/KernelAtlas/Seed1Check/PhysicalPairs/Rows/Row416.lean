import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row416

private def oHint (j : Nat) : Nat := (if j < 450 then (if j < 442 then (if j = 441 then 0xd1eadc9d4f72d61fc46ebe53e6911fffd05 else 0) else (if j = 442 then 0xd32d3d516b6b963f505cbe13360d62ffceb else 0)) else (if j < 452 then (if j = 450 then 0xd36caccd576e946ffc77c811b6953ef80fe else 0) else (if j < 454 then (if j = 452 then 0xd22c5c4d4071d5effc89cf9366890feb92b else 0) else (if j = 454 then 0xd36f0ce1596ad47ffc7ed050867d57eb90d else 0))))

private def uHint (j : Nat) : Nat := (if j < 440 then (if j < 429 then (if j < 426 then (if j < 424 then (if j = 423 then 0x803ff51236bd4f0a9df7389e9682f6e94fb else 0) else (if j = 424 then 0x803ff37611af54cb12453c5f4692e6f08cc else 0)) else (if j < 427 then (if j = 426 then 0x803ff4b1e8c34ccb0e4f3d9f968310e3cd0 else 0) else (if j = 427 then 0x803ff5ed96d8cd19ca413a20968309deced else 0))) else (if j < 432 then (if j < 430 then (if j = 429 then 0x803ff421c9aa52fbee5e405fa6a709e6cb1 else 0) else (if j = 430 then 0x803ff5856bc0d2aae64c3ce0a6a702e20cd else 0)) else (if j < 434 then (if j = 432 then 0x803ff5b97cc48beb7668412086972ed7cbe else 0) else (if j < 435 then (if j = 434 then 0x803ff63523da4b7a928638e136d721df8b5 else 0) else (if j = 435 then 0x803ff57cf3ca8f7b52b640a1e6c328db495 else 0))))) else (if j < 577 then (if j < 477 then (if j < 459 then (if j = 440 then 0x803ff27971ce8cfbaafd42e1e6a74af181a else 0) else (if j = 459 then 0x800017d26c67ea04b63477a4e5d6b659245 else 0)) else (if j < 575 then (if j = 477 then 0x803aaffd9e4a57c8a1a1f41526865137e01 else 0) else (if j = 575 then 0x80001b49a962af24b1e2b1d76695f64fae5 else 0))) else (if j < 615 then (if j < 582 then (if j = 577 then 0x80001b299d536cc635f9b317e689f14f2e3 else 0) else (if j = 582 then 0x80001b717d5b6765ea4fb4583675f6526ca else 0)) else (if j < 745 then (if j = 615 then 0x8000195e9c68e863b1f57ba9e559bd73aa3 else 0) else (if j < 746 then (if j = 745 then 0x80028bc801c52264aea49ad907b20d193ac else 0) else (if j = 746 then 0x80065bd401c0a274d2a89898e7e62a29f4a else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 416 oHint uHint (416+k)) 352 15 := by
  decide +kernel


theorem checked : Rows 416 417 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row416

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
