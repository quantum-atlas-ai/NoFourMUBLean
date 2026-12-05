import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row070

private def orth (j : Nat) : Nat := (if j < 177 then (if j < 93 then (if j < 59 then (if j < 14 then (if j < 2 then (if j = 0 then 0xc36f3f8f6fcccaffd515a597e90f1fa481 else 0) else (if j = 2 then 0x708014eba64113ff6903377d94e130e8d3f else 0)) else (if j < 58 then (if j = 14 then 0xf1f5934bc95b1472e3fa39bff1cd4a70b9b else 0) else (if j = 58 then 0xf3f0b423b27515e19bae363ff4c8df4bfe9 else 0))) else (if j < 75 then (if j < 67 then (if j = 59 then 0x59006f28615c995f44fefe90c3054cffcee else 0) else (if j = 67 then 0x75402457e255514ed0ec4b78e3bd25ffd33 else 0)) else (if j < 77 then (if j = 75 then 0x5502ce84f956dcfe9098d9d2c5b0bdffd45 else 0) else (if j < 84 then (if j = 77 then 0x7f0014df5a54f944c557383383cf5882992 else 0) else (if j = 84 then 0x21ff4600f0eb52fffcb42ce0bf28f9df103 else 0))))) else (if j < 128 then (if j < 117 then (if j < 97 then (if j = 93 then 0xcf786d280171a502e3e7dd5763890c7375a else 0) else (if j = 97 then 0xac801707af4e7c72150a4bffe27bf73e546 else 0)) else (if j < 124 then (if j = 117 then 0x6b001fa4d352947f04f2e55ba54498f58f1 else 0) else (if j = 124 then 0x75801e3d2c63d50e94c1cc5c15609ceb96c else 0))) else (if j < 155 then (if j < 147 then (if j = 128 then 0x1bfe557d37f84c8ffcc250637d352ee846c else 0) else (if j = 147 then 0x5f344991ae1479f85e25d115dbd5dffcac else 0)) else (if j < 160 then (if j = 155 then 0x8a0016779e48b7c3a93e43b873ffaa61d3a else 0) else (if j < 169 then (if j = 160 then 0x6d40143ba05a904ebd3548bae3fd7de8513 else 0) else (if j = 169 then 0xf4f3e2f3a37e55d35b75483ff3793a4d794 else 0)))))) else (if j < 250 then (if j < 229 then (if j < 200 then (if j < 191 then (if j = 177 then 0x83001563a450bc83751c34b802dfac79566 else 0) else (if j = 191 then 0x924017039b343ac4bcfa2339f4c750655bf else 0)) else (if j < 204 then (if j = 200 then 0x8a401ee91f618fbeb4f9d7e384c08add53b else 0) else (if j = 204 then 0xe8ed74977b7015423fbc34fff3f54d5638c else 0))) else (if j < 235 then (if j < 231 then (if j = 229 then 0x17f724c4aef653af912944584ffcbde890d else 0) else (if j = 231 then 0xf16c92c78887d2f3af8e49bff2f5834a773 else 0)) else (if j < 237 then (if j = 235 then 0xe93ac48fd54656622fff31f9c380db7abf8 else 0) else (if j < 247 then (if j = 237 then 0x858014efb148962ec0e04639e49cebedd81 else 0) else (if j = 247 then 0x64401e0105589a6e80d4e69434f8ffe7948 else 0))))) else (if j < 337 then (if j < 266 then (if j < 258 then (if j = 250 then 0x5fc15567dd4753ae7cd43a7615711affd41 else 0) else (if j = 258 then 0x75001e5cb565d42eed20ecdad3192fe850a else 0)) else (if j < 279 then (if j = 266 then 0x8b4013cb995451cf91244d3f734540e153f else 0) else (if j < 302 then (if j = 279 then 0x7840147b866278534d7b4eb4e313a87f90f else 0) else (if j = 302 then 0x674b428b9ed0edf91b74cce1ffcebfdd0a else 0)))) else (if j < 366 then (if j < 358 then (if j = 337 then 0x97c2162b8d653972253560784283ff4f120 else 0) else (if j = 358 then 0xa7001787a432f73411393c3e948b7048972 else 0)) else (if j < 384 then (if j = 366 then 0xe9b4a4b7b45b51f253ff29bbd3894665fdd else 0) else (if j < 388 then (if j = 384 then 0xd6fa447f873bd64423ff3d75d205729077a else 0) else (if j = 388 then 0x9201952b6f4a545f8cf63d7ff46520d2589 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 339 then (if j < 258 then (if j = 237 then 0x8000191d8788eaa6f9a68cdb77762778631 else 0) else (if j = 258 then 0x80001881daa818a632516c9fa8660e77e4d else 0)) else (if j < 398 then (if j = 339 then 0x800019f26f745ca4b64e8c62d5da276de4d else 0) else (if j = 398 then 0x803ffc30ff85636d385d5da8b5cb0d735b3 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 70 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 70 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 70 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 70 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 70 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 70 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 70 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 70 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 70 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 70 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 70 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 70 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 70 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 70 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 70 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 70 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 70 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 70 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 70 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 70 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 70 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 70 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 70 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 70 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 70 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 70 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 70. -/
theorem checked : Rows 70 71 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row070

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
