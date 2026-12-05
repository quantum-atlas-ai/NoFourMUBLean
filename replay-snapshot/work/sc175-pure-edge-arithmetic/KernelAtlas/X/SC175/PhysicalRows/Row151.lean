import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row151

private def orth (j : Nat) : Nat := (if j < 162 then (if j < 99 then (if j < 59 then (if j < 31 then (if j < 25 then (if j = 0 then 0x7abff3a3728b1552878444bd74353147bbb else 0) else (if j = 25 then 0xbc807ffd1e4bd39ff87de5dc453432f9541 else 0)) else (if j < 35 then (if j = 31 then 0xca7b92e7a85f4e8ffd3c557e02c167ecd00 else 0) else (if j = 35 then 0xddfdf4a132ddc9bffd945112de4d5df50ca else 0))) else (if j < 78 then (if j < 75 then (if j = 59 then 0x7d7ff63f4649fa04654c32b773f33372dc6 else 0) else (if j = 75 then 0x7c3ff79b7248ba12fd26427dd367984a181 else 0)) else (if j < 84 then (if j = 78 then 0xd13a742fb35c8e2ffcef397eb3c576efd0a else 0) else (if j = 84 then 0x813ff4f75b4dd7d333e937b752d97883f6f else 0)))) else (if j < 136 then (if j < 124 then (if j < 117 then (if j = 99 then 0xcd3764b73958143fb9093ffff44960cad65 else 0) else (if j = 117 then 0x783ff69b63543503f9594ef3f4639465145 else 0)) else (if j < 128 then (if j = 124 then 0x6bbff56f7e67fc31dd4e51bac20bd15dd44 else 0) else (if j = 128 then 0x877ff5737c6896c133cd303c14d913587d4 else 0))) else (if j < 147 then (if j < 144 then (if j = 136 then 0xd23a546bca5c90bf20d746b843e147ffd24 else 0) else (if j = 144 then 0xdf75d5439a4f545ffc9530ff04951ae7571 else 0)) else (if j < 149 then (if j = 147 then 0x7afcf44f5c87d3921fb13bbff40d6544b99 else 0) else (if j < 150 then (if j = 149 then 0xf33b05b10ce0d2bffcdc361b2ef515e6d09 else 0) else (if j = 150 then 0x87c01ed4d5591acf4095ef5273f0edfc142 else 0)))))) else (if j < 247 then (if j < 208 then (if j < 165 then (if j < 163 then (if j = 162 then 0xd0b914277a5811dfe1084e7ff3292bdd15f else 0) else (if j = 163 then 0x9d401ef0e96510af00fce55c73b4d2f0922 else 0)) else (if j < 200 then (if j = 165 then 0x40442ca8016925d373f8e413e3b4f779769 else 0) else (if j = 200 then 0x67fff4eb596cb873356753b152f3c379538 else 0))) else (if j < 229 then (if j < 210 then (if j = 208 then 0xe034d4cbb44bd6cf10bb3a3625c91affd2b else 0) else (if j = 210 then 0xf1b4440d71f88d4ffcd75825dda91bd7c5e else 0)) else (if j < 230 then (if j = 229 then 0x777ff387707056439ba44df8d2b16e6b375 else 0) else (if j < 245 then (if j = 230 then 0xf7b1d4d4f1f3504ffd0a409cbf40f0e84d2 else 0) else (if j = 245 then 0x92401e3d285858de7cbce153d560ddea95f else 0))))) else (if j < 302 then (if j < 287 then (if j < 251 then (if j = 247 then 0x797ff5fb924fbcd2b13a36bb02db9771563 else 0) else (if j = 251 then 0x827ff5276561d813238245b484bd196f39e else 0)) else (if j < 290 then (if j = 287 then 0x9a41cf84b155165ea90aeb541508e9ffce8 else 0) else (if j = 290 then 0xe97694bcf0e58c6fad9a4c52cea120ffcdc else 0))) else (if j < 336 then (if j < 333 then (if j = 302 then 0x78bf830b77845512cbb2453ff2757858777 else 0) else (if j = 333 then 0x81401f148d54d87f64fbffd513792aea8fe else 0)) else (if j < 339 then (if j = 336 then 0xa340bf5cfd4c995ec4b5e4529618a4ffd1d else 0) else (if j < 344 then (if j = 339 then 0x7affb463986f11a1efff303de2d174633ae else 0) else (if j = 344 then 0xf2b613ad27f90c7ffd435f9b5dfcf6fbc69 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 327 then (if j = 136 then 0x800018dd7e901e87ce2f9419b725ff7be5d else 0) else (if j = 327 then 0x803ffc5e567b68103a175917dae9c4c0d9c else 0)) else (if j < 390 then (if j = 365 then 0x803ff77e5c12ee33cba66a19db356fb959a else 0) else (if j = 390 then 0x800019624d9d1fb6196591a125b23775e2d else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 151 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 151 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 151 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 151 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 151 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 151 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 151 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 151 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 151 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 151 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 151 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 151 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 151 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 151 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 151 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 151 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 151 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 151 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 151 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 151 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 151 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 151 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 151 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 151 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 151 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 151 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 151. -/
theorem checked : Rows 151 152 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row151

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
