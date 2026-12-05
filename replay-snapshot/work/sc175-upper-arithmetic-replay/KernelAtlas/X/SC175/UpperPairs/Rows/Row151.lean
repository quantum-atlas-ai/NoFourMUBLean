import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row151
private def orth (j : Nat) : Nat := (if j < 247 then (if j < 208 then (if j < 165 then (if j < 163 then (if j = 162 then 0xd0b914277a5811dfe1084e7ff3292bdd15f else 0) else (if j = 163 then 0x9d401ef0e96510af00fce55c73b4d2f0922 else 0)) else (if j < 200 then (if j = 165 then 0x40442ca8016925d373f8e413e3b4f779769 else 0) else (if j = 200 then 0x67fff4eb596cb873356753b152f3c379538 else 0))) else (if j < 229 then (if j < 210 then (if j = 208 then 0xe034d4cbb44bd6cf10bb3a3625c91affd2b else 0) else (if j = 210 then 0xf1b4440d71f88d4ffcd75825dda91bd7c5e else 0)) else (if j < 230 then (if j = 229 then 0x777ff387707056439ba44df8d2b16e6b375 else 0) else (if j < 245 then (if j = 230 then 0xf7b1d4d4f1f3504ffd0a409cbf40f0e84d2 else 0) else (if j = 245 then 0x92401e3d285858de7cbce153d560ddea95f else 0))))) else (if j < 302 then (if j < 287 then (if j < 251 then (if j = 247 then 0x797ff5fb924fbcd2b13a36bb02db9771563 else 0) else (if j = 251 then 0x827ff5276561d813238245b484bd196f39e else 0)) else (if j < 290 then (if j = 287 then 0x9a41cf84b155165ea90aeb541508e9ffce8 else 0) else (if j = 290 then 0xe97694bcf0e58c6fad9a4c52cea120ffcdc else 0))) else (if j < 336 then (if j < 333 then (if j = 302 then 0x78bf830b77845512cbb2453ff2757858777 else 0) else (if j = 333 then 0x81401f148d54d87f64fbffd513792aea8fe else 0)) else (if j < 339 then (if j = 336 then 0xa340bf5cfd4c995ec4b5e4529618a4ffd1d else 0) else (if j < 344 then (if j = 339 then 0x7affb463986f11a1efff303de2d174633ae else 0) else (if j = 344 then 0xf2b613ad27f90c7ffd435f9b5dfcf6fbc69 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j = 327 then 0x803ffc5e567b68103a175917dae9c4c0d9c else 0) else (if j < 390 then (if j = 365 then 0x803ff77e5c12ee33cba66a19db356fb959a else 0) else (if j = 390 then 0x800019624d9d1fb6196591a125b23775e2d else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 151 orth unbiased (151 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 1 (fun d => checkPair 151 orth unbiased (151 + (256 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 151 pass both released edge tests. -/
theorem checked : Rows 151 152 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
  · exact window176
  · exact window192
  · exact window208
  · exact window224
  · exact window240
  · exact window256
end Row151

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
