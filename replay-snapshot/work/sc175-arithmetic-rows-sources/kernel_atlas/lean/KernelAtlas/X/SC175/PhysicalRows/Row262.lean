import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row262

private def orth (j : Nat) : Nat := (if j < 161 then (if j < 116 then (if j < 60 then (if j < 23 then (if j = 18 then 0xceb8d5cb2d52d36ffce03a7b85b555dad32 else 0) else (if j < 24 then (if j = 23 then 0xeff586376444fff18d9b3a3e12f7936714b else 0) else (if j = 24 then 0xcd78258f2452934ffcfc497df4b914d2d70 else 0))) else (if j < 86 then (if j < 79 then (if j = 60 then 0x97c0457b3b6618213bff2c3a44856a5b3b6 else 0) else (if j = 79 then 0x877ff47969f8507ed4dc5e9dadb137e5c72 else 0)) else (if j < 113 then (if j = 86 then 0xecb7b71f4a52be013179503b32f7ff4892f else 0) else (if j = 113 then 0x6d7fffcd694012ceb8cbd65846e039f2d67 else 0)))) else (if j < 131 then (if j < 120 then (if j = 116 then 0x7ebfffd5224ccd0eed2cee597500c6e9106 else 0) else (if j < 125 then (if j = 120 then 0xeaff36c760337ff2a97933fb63afbb5bd66 else 0) else (if j = 125 then 0x8f40157716635ae2b7a440b374e9486d790 else 0))) else (if j < 156 then (if j < 139 then (if j = 131 then 0x8a3ff5318ef18f9ee4ae4f61bde57bccc81 else 0) else (if j = 139 then 0x88fff42d52e48aaef1ac5ad03e6194ea0be else 0)) else (if j < 159 then (if j = 156 then 0x753fff550b46174f3cc5f44fb4dce0f4d49 else 0) else (if j = 159 then 0xe0f9645b655e904ffd0748b7e50d6ef88cc else 0))))) else (if j < 272 then (if j < 209 then (if j < 189 then (if j = 161 then 0x73bfff5d84554b1e0d1cd7de85fc76d8d61 else 0) else (if j < 205 then (if j = 189 then 0x81fff30135fa0c4f518b62948ebd45f1c72 else 0) else (if j = 205 then 0xdbb5f3833c5f11affd4f5a3b64654ee44ea else 0))) else (if j < 253 then (if j < 218 then (if j = 209 then 0x79ff2ffd0d3d948f44e4ed17657488f551c else 0) else (if j = 218 then 0xd133f44ae36611fffd54587f34317dbb536 else 0)) else (if j < 254 then (if j = 253 then 0x7bfff42912fb909f591850177f2d14e9cc2 else 0) else (if j = 254 then 0x8b4344a31786d991eb933e7ff4d17743351 else 0)))) else (if j < 314 then (if j < 308 then (if j < 282 then (if j = 272 then 0xc53475a2dc5893efc12c4bfff4d95db2576 else 0) else (if j = 282 then 0x74be3f093b4899ae98a0d652363083ffd75 else 0)) else (if j < 311 then (if j = 308 then 0xdab9b4ffa44fd1dfe8c64479e4e4f0ffd29 else 0) else (if j = 311 then 0xdeb9f7ff3c327e62b16935bff3b36d475b5 else 0))) else (if j < 355 then (if j < 335 then (if j = 314 then 0xd7b4b4db2f5d504ffd23457eb4e181d38f9 else 0) else (if j = 335 then 0x733ffefd5c4d518f44c6eb1a14b49ad9986 else 0)) else (if j < 396 then (if j = 355 then 0x723eeffcf23719aec0e9ea8f4640bdff918 else 0) else (if j = 396 then 0x84bff4ed2de74e4f1d5044d5bee962df0fa else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 377 then (if j = 314 then 0x800018fe2277dc26027f9750c8c5fc87a4c else 0) else (if j < 401 then (if j = 377 then 0x800015e69b93df76d5f174dbc89e5876a18 else 0) else (if j = 401 then 0x803f3f20019be1b5824dfba1b4e19b4b9f5 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 262 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 262 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 262 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 262 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 262 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 262 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 262 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 262 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 262 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 262 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 262 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 262 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 262 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 262 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 262 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 262 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 262 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 262 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 262 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 262 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 262 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 262 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 262 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 262 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 262 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 262 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 262. -/
theorem checked : Rows 262 263 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row262

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
