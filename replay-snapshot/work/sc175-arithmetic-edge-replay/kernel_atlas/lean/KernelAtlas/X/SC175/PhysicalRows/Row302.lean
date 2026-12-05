import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row302

private def orth (j : Nat) : Nat := (if j < 168 then (if j < 83 then (if j < 45 then (if j < 12 then (if j = 6 then 0x7e3ff931543f70d46b3c47d9b4635951f8f else 0) else (if j < 22 then (if j = 12 then 0x7a3ff98d122c3744634f385c63d77e3dfee else 0) else (if j = 22 then 0x79c01d40ebe72134bce8e653fff90f5eca0 else 0))) else (if j < 71 then (if j < 70 then (if j = 45 then 0xffed864434f2142ffd323f4ade2cd8dce80 else 0) else (if j = 70 then 0xf9f4b4cce1ffcebfdd0a428b9ed0edf91b7 else 0)) else (if j < 72 then (if j = 71 then 0xf8ee24f515fecceffce5404aeff4e9ec5bb else 0) else (if j = 72 then 0x8b7ff57fb82ddad4f74835b818351c46369 else 0)))) else (if j < 122 then (if j < 104 then (if j < 94 then (if j = 83 then 0xe4f6e588b2ffd524777d3c58ff1cd04bbbb else 0) else (if j = 94 then 0x857ff477b03059c68f32353606716a3bbd9 else 0)) else (if j < 118 then (if j = 104 then 0x85bec55fff199605d76f257c16613b42fcb else 0) else (if j = 118 then 0x71fff83d431737b5c7664d96944fb7323cf else 0))) else (if j < 157 then (if j < 151 then (if j = 122 then 0xaa001df488f85bf3d964d498bf78426e54a else 0) else (if j = 151 then 0x87bf8453ff275785877730b77845512cbb2 else 0)) else (if j < 158 then (if j = 157 then 0xecf3d60c9bffd8d33f8721178f0ce468bbc else 0) else (if j = 158 then 0x99401dd4fbed5804853ae154ee6ca861167 else 0))))) else (if j < 275 then (if j < 225 then (if j < 182 then (if j < 180 then (if j = 168 then 0xe1b315e8b3ffd5243b752bd76e0d15523fc else 0) else (if j = 180 then 0xd3ba64b0efffcfc55f934e947f811b387a4 else 0)) else (if j < 224 then (if j = 182 then 0xd133f5190cfa53d523413fd69cd94b463ff else 0) else (if j = 224 then 0xde783570bbffd0649fbd2cd2eff52c4f7b7 else 0))) else (if j < 268 then (if j < 259 then (if j = 225 then 0x763ff6e16c37f5b5bf344299d6af593ef5b else 0) else (if j = 259 then 0x8d401e690af4d98484cef1517f2cd54fd44 else 0)) else (if j < 271 then (if j = 268 then 0x863ce417a82918b7634b3a7675c5493e3ff else 0) else (if j = 271 then 0x8d7ff5c7f20d9865538d2b3f26b0c953b9e else 0)))) else (if j < 322 then (if j < 292 then (if j < 288 then (if j = 275 then 0x71801c34edee9c959d1dde979ed52e4b0fe else 0) else (if j = 288 then 0xffedd598b1fad41ffcbe37104f88b1f95a7 else 0)) else (if j < 304 then (if j = 292 then 0xeb74345d56f70b8f951a57ca1ffd07e6d5f else 0) else (if j = 304 then 0x7c7ff6c9822d3315eb6d529246838e45350 else 0))) else (if j < 374 then (if j < 373 then (if j = 322 then 0xf66ed404e6f6509ffd395d086eccd1e29f7 else 0) else (if j = 373 then 0xd43b04c916ffd1f4a7724350be2564433f0 else 0)) else (if j < 395 then (if j = 374 then 0x68c01dd4dbf71e6490caff53fe813a448d8 else 0) else (if j = 395 then 0x76801c946bf2a1f50944df9a3f14f6568c9 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j < 355 then (if j = 297 then 0x80001629f9b82645d9c48d9d9a61fd87d3d else 0) else (if j = 355 then 0x803ffc8e3761541a953b455c49ae9875e4d else 0)) else (if j < 405 then (if j = 403 then 0x803f9c3fff665be2acf0412d0b7888bc1d7 else 0) else (if j = 405 then 0x8038c5150f8de7d3ebffb55e59c96c7d174 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 302 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 302 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 302 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 302 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 302 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 302 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 302 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 302 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 302 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 302 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 302 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 302 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 302 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 302 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 302 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 302 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 302 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 302 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 302 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 302 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 302 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 302 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 302 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 302 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 302 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 302 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 302. -/
theorem checked : Rows 302 303 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row302

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
