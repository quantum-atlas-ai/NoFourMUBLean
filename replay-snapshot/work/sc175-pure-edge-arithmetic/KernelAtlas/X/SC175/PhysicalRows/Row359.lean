import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row359

private def orth (j : Nat) : Nat := (if j < 163 then (if j < 99 then (if j < 35 then (if j < 31 then (if j = 25 then 0xbdc79ffd6045909e94dededfe5e06ae1d1d else 0) else (if j = 31 then 0xbdbb63034865cd1ffd9268be43716fdb0c2 else 0)) else (if j < 75 then (if j = 35 then 0xcd3ff3193dd2492f8a4061c9aeb594f74c1 else 0) else (if j < 78 then (if j = 75 then 0x7d3ff61b4b42beb2859a40bf63736e57561 else 0) else (if j = 78 then 0xc2b9842340654deffd45543e346181dacc9 else 0)))) else (if j < 144 then (if j < 124 then (if j = 99 then 0xbef6748acd6192bffd62597f14d575b6528 else 0) else (if j < 136 then (if j = 124 then 0x6d7f93eb535dfff209bc4cbbc263936e52e else 0) else (if j = 136 then 0xcefd03af985f0cbffd3757bc33e93bfa0c2 else 0))) else (if j < 150 then (if j = 144 then 0xd27534d7315a121ffd114a3f04fd30d1932 else 0) else (if j < 162 then (if j = 150 then 0x95810ffced4b955ef0d4f356746ccff7d03 else 0) else (if j = 162 then 0xc43843f71e5f509fc56f5ebff3dd3bc8d32 else 0))))) else (if j < 247 then (if j < 210 then (if j < 200 then (if j = 163 then 0xaa833ffd35594ade5d22e3a0b49cb2e5cf6 else 0) else (if j < 208 then (if j = 200 then 0x67fff3832965fc9311d24fb332e78889529 else 0) else (if j = 208 then 0xe1b823e7914f128ffd124afaf59903fe8c3 else 0))) else (if j < 230 then (if j = 210 then 0xe677125987f24c2ffd59661d2eb14ce101a else 0) else (if j < 245 then (if j = 230 then 0xf035c31cfaebcf3fe5a34f93fffd12f08b0 else 0) else (if j = 245 then 0xa0c01ff9264a11fe90f1ed98058cb5e910d else 0)))) else (if j < 333 then (if j < 287 then (if j = 247 then 0x79be64c35c473ff2c9a73abb73175b7c94d else 0) else (if j < 290 then (if j = 287 then 0xa6456ffd0b4a91be092fe4d935c8d0f2ccd else 0) else (if j = 290 then 0xdaf8f3a0f6d84d5ed2385d4b4eb14effcdf else 0))) else (if j < 336 then (if j = 333 then 0x90001fc0d247144f1d17fdd9a420f3e80d3 else 0) else (if j < 344 then (if j = 336 then 0xac44bffd2643d4ce10fde1d7e670a5f14f5 else 0) else (if j = 344 then 0xe578927929f20c9f55d469d40e8521ffc58 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 290 then (if j < 251 then (if j < 230 then (if j = 99 then 0x8000194e397865d3be47af8fd7c2548f9c4 else 0) else (if j = 230 then 0x80001969af7e24e6edf6ad9825e25f88dcc else 0)) else (if j < 258 then (if j = 251 then 0x800019a4f3712ae949e0b19287328fa9113 else 0) else (if j = 258 then 0x80001b6d79a4cf483a17b414788dd287dd5 else 0))) else (if j < 339 then (if j < 327 then (if j = 290 then 0x8000181279799c7875baa99d06266b7fd95 else 0) else (if j = 327 then 0x803ff9ca7d76a2425e7d71573ac1ecbf130 else 0)) else (if j < 365 then (if j = 339 then 0x8000196dc3801f58b9bea195783e459a565 else 0) else (if j < 378 then (if j = 365 then 0x803ff70a753d64745b7786d8ab05b6b7d05 else 0) else (if j = 378 then 0x803ff885c7bb1f37a1528e1b551de1902ab else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 359 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 359 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 359 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 359 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 359 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 359 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 359 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 359 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 359 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 359 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 359 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 359 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 359 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 359 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 359 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 359 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 359 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 359 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 359 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 359 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 359 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 359 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 359 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 359 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 359 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 359 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 359. -/
theorem checked : Rows 359 360 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row359

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
