import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row314

private def orth (j : Nat) : Nat := (if j < 146 then (if j < 61 then (if j < 48 then (if j < 15 then (if j = 3 then 0x72f558befb55aef0eb489fef747ce34fa else 0) else (if j < 28 then (if j = 15 then 0x81c01d30e1605f5e48cbde15747d0fee14b else 0) else (if j = 28 then 0x77ab520c5f54deffd413cdc4f4cccf64d0 else 0))) else (if j < 50 then (if j = 48 then 0x7c7e5347aa6a96328fd444fff321135c3a3 else 0) else (if j < 52 then (if j = 50 then 0x2178d3cbff4cd26f48e3487e23a8fffdd1d else 0) else (if j = 52 then 0x7f0b49cd7ffd02f293754e01e74a3eecb1 else 0)))) else (if j < 98 then (if j < 73 then (if j = 61 then 0x7bfff6efad4d7912f516423dc3a3af47966 else 0) else (if j < 87 then (if j = 73 then 0x18f2b463f34417fe7cc744b94544c5ffd46 else 0) else (if j = 87 then 0x6d001e88bd595afdd119e717f590e6ea0f3 else 0))) else (if j < 138 then (if j < 129 then (if j = 98 then 0x7a7ff3abb23dd8c427d84db902511088f72 else 0) else (if j = 129 then 0x843ff39f9a6995f36ba0483c93a92d563a8 else 0)) else (if j < 143 then (if j = 138 then 0x7100fdecc0621f9d98ded61455a8e6ffd14 else 0) else (if j = 143 then 0x723ff727b24173842d3c45f985178a50d3f else 0))))) else (if j < 244 then (if j < 216 then (if j < 173 then (if j = 146 then 0x807ff4fbb35af8235d4b45b95347ab6ad2f else 0) else (if j < 207 then (if j = 173 then 0x83401f04275b1e8e951ff8d413d11efd0d7 else 0) else (if j = 207 then 0x11b5350491e0d59e95ac40d37ffcb5f0551 else 0))) else (if j < 232 then (if j = 216 then 0x7dff63d7a24955e3a3ff3c3d82055e78f76 else 0) else (if j < 241 then (if j = 232 then 0x21f4a47b9c4995af6ceb44bff45cf6dd56e else 0) else (if j = 241 then 0x777ff637ba41f7e471182ef8f47b836a16d else 0)))) else (if j < 293 then (if j < 257 then (if j = 244 then 0xa3713b3fe3558dfccc22ffed610baffd16 else 0) else (if j < 262 then (if j = 257 then 0x74bff3b3d05097729be441fcb340d472bbf else 0) else (if j = 262 then 0x28b4b457eb4e181d38f94db2f5d504ffd23 else 0))) else (if j < 343 then (if j < 317 then (if j = 293 then 0x1efa6307ff46142f710a3ffe74d11afb8de else 0) else (if j = 317 then 0x80fff2c7a667167367cd4bffb2215c62b68 else 0)) else (if j < 356 then (if j = 343 then 0x93401de87b5b629e14f0f00fd4313bfd107 else 0) else (if j = 356 then 0x1171a5689aedd47e35815216ae68a5ffd10 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 346 then (if j < 293 then (if j < 262 then (if j = 244 then 0x800019f9946ba2b6ca6399600715bd6ae6e else 0) else (if j = 262 then 0x800019750c8c5fc87a4c8fe2277dc26027f else 0)) else (if j < 332 then (if j = 293 then 0x8000191da28619a6deae925fa799966aa98 else 0) else (if j < 333 then (if j = 332 then 0x8000162e3e92a3386da06663f9022187da8 else 0) else (if j = 333 then 0x803ffb4639826305795fb9a0956d4094a24 else 0)))) else (if j < 379 then (if j < 362 then (if j = 346 then 0x8000184a6a9f5765ca2066e6c8ed9768e84 else 0) else (if j < 365 then (if j = 362 then 0x800015566877e9c6363d6b25f7fe1c60658 else 0) else (if j = 365 then 0x80001871f839eab656c688dd96ca0d70a83 else 0))) else (if j < 394 then (if j = 379 then 0x8000178adf37a07c115668e1d92e167fddf else 0) else (if j < 401 then (if j = 394 then 0x803ffc4201739588f98b58a91656bd6f9fd else 0) else (if j = 401 then 0x803e293401c764186e3977ace6211c71ee9 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 314 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 314 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 314 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 314 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 314 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 314 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 314 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 314 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 314 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 314 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 314 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 314 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 314 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 314 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 314 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 314 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 314 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 314 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 314 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 314 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 314 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 314 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 314 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 314 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 314 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 314 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 314. -/
theorem checked : Rows 314 315 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row314

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
