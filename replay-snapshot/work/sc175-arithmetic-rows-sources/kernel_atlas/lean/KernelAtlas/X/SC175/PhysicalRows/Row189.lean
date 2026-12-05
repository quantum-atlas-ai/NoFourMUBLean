import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row189

private def orth (j : Nat) : Nat := (if j < 148 then (if j < 87 then (if j < 50 then (if j < 39 then (if j < 20 then (if j = 15 then 0xdafc19394f263323a7b05450b2b7e7447ff else 0) else (if j = 20 then 0x863ffde14befded44081fdce1ee9284dd0f else 0)) else (if j < 48 then (if j = 39 then 0x8a7ffc3156e8df550cc2f2d17e197c46105 else 0) else (if j = 48 then 0xdab704294ffb11e38bbc440ece79334cfff else 0))) else (if j < 74 then (if j < 73 then (if j = 50 then 0x83bff55d97ee4dbf74a246cb1fece8ed99b else 0) else (if j = 73 then 0x75bff5b921edd32fa49f3f0d4e64ccf1206 else 0)) else (if j < 81 then (if j = 74 then 0x884015a75f3ad8d4fb813778f7110d5137f else 0) else (if j = 81 then 0xaf40153bb94816d38b8a3437d94d493733b else 0)))) else (if j < 133 then (if j < 101 then (if j < 98 then (if j = 87 then 0xdbf4c8a1712474c3b39f45d1d437a646fff else 0) else (if j = 98 then 0xcabc15a0f7f415625be538d5cffc9a5cbb7 else 0)) else (if j < 129 then (if j = 101 then 0x7bbffcc91ae45e148d1edd940de0e661d65 else 0) else (if j = 129 then 0xe478c53ce9fb8e73fff43ed41ffcda40fe9 else 0))) else (if j < 138 then (if j < 137 then (if j = 133 then 0x9c00157fc9291763e3c728fc789cdf44380 else 0) else (if j = 137 then 0x92c014cfac33d395e3a22cfc261146413be else 0)) else (if j < 140 then (if j = 138 then 0xec7607258513b684ffbe4f8de4cfd936bff else 0) else (if j = 140 then 0x823ffde155e4d93464f4e04dee4cd565da2 else 0))))) else (if j < 257 then (if j < 232 then (if j < 216 then (if j < 173 then (if j = 148 then 0xbec0e4dfff3b54a33fc51e77b909572c7c3 else 0) else (if j = 173 then 0xe6f7b76516323ac37fbf1ed8f56ba93d3ff else 0)) else (if j < 227 then (if j = 216 then 0xd439858d0febd0e397ec34118ffd0f5b79d else 0) else (if j = 227 then 0x887ffccd32e260e4f8c6df0f6fe1135fd03 else 0))) else (if j < 244 then (if j < 242 then (if j = 232 then 0x83bff57134eb4f5fc0de5486ff0cebdda1c else 0) else (if j = 242 then 0x80bffd3d60e554751d2de092fc30e654e0a else 0)) else (if j < 249 then (if j = 244 then 0x7d3ff6811ddd950e90d844d01e40e7e1dee else 0) else (if j = 249 then 0xb1c0133faf40d55567d03db637e54627fc9 else 0)))) else (if j < 343 then (if j < 293 then (if j < 262 then (if j = 257 then 0xc938955d33f6d582b3973a94bdbcff57fff else 0) else (if j = 262 then 0x7e7ff62948ebd45f1c7230135fa0c4f518b else 0)) else (if j < 317 then (if j = 293 then 0x843ff5cdc6e28ebe24c947107fe0faea143 else 0) else (if j = 317 then 0xd4b624b13fe5d2c413cf544ffffd0a5335a else 0))) else (if j < 362 then (if j < 346 then (if j = 343 then 0xe9fcb6ad5b2df8434fec2a91d59fc2447ff else 0) else (if j = 346 then 0xc8fac929663e31c2d3883d97f39364513ff else 0)) else (if j < 363 then (if j = 362 then 0xdeb258095715b6c4f3a9600ea417ff40392 else 0) else (if j < 372 then (if j = 363 then 0x798015338c24d7958bba327d95f0cc52fcc else 0) else (if j = 372 then 0xccb905d8e0f2d4e3c3a33bda4d74e34bbff else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 362 then (if j = 327 then 0x803fff99dd30e596897fc3d5e9e163cf07c else 0) else (if j = 362 then 0x800015ba6186a8e7a1a263e3d9a581a11c7 else 0)) else (if j < 385 then (if j = 379 then 0x80001966d829d8b9ee24852759196272207 else 0) else (if j = 385 then 0x803c61fa8effcf46925c3e22bde106b7980 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 189 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 189 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 189 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 189 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 189 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 189 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 189 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 189 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 189 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 189 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 189 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 189 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 189 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 189 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 189 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 189 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 189 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 189 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 189 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 189 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 189 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 189 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 189 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 189 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 189 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 189 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 189. -/
theorem checked : Rows 189 190 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row189

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
