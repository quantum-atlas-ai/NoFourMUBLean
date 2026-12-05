import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row244
private def orth (j : Nat) : Nat := (if j < 311 then (if j < 282 then (if j < 254 then (if j = 253 then 0x7b3ff52cbde6141e4d8d52d38ea919e4529 else 0) else (if j < 272 then (if j = 254 then 0x81c2f41741919402cf8247bff4159638b65 else 0) else (if j = 272 then 0xd6b584735c5ed23f012a47bff39d79c8562 else 0))) else (if j < 284 then (if j = 282 then 0x7ffd0f28f56699fd78aacc54e5b4ccffd49 else 0) else (if j < 308 then (if j = 284 then 0xedb2432f3058bff4d17034b2c2cb5a959a0 else 0) else (if j = 308 then 0xd3f3e4b7c95c53cd351050b094d53fffd42 else 0)))) else (if j < 352 then (if j < 314 then (if j = 311 then 0xe5f4464f733b7ff425052dfac38b85621ae else 0) else (if j < 335 then (if j = 314 then 0xf63712ffed610baffd163b3fe3558dfccc2 else 0) else (if j = 335 then 0x813fff34fb68536e08dee31be410eede14c else 0))) else (if j < 361 then (if j < 355 then (if j = 352 then 0xa8c013f76f65d253f3db42bb3225af68b69 else 0) else (if j = 355 then 0x7d3d2fe0bb5459adccefded1b5f0f0ffcff else 0)) else (if j < 380 then (if j = 361 then 0x654064db778f515113bd36fff5b143247e7 else 0) else (if j = 380 then 0xef6f35bb784f3ff2a138403f92b79e56d60 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 377 then (if j < 361 then (if j = 314 then 0x8000199600715bd6ae6e9f9946ba2b6ca63 else 0) else (if j = 361 then 0x800016ce1f41608ace6da2d716265a9b9b2 else 0)) else (if j < 380 then (if j = 377 then 0x8000157ed08c1ff70de079e137726f60e38 else 0) else (if j = 380 then 0x800016f65b7ddc39c5bd9d98f75e0280e20 else 0))) else (if j < 401 then (if j < 396 then (if j = 386 then 0x803f54cc01c22ea8d6a68225b3c75916af9 else 0) else (if j = 396 then 0x80001aa65091dc46596797a4457a5e63615 else 0)) else (if j < 404 then (if j = 401 then 0x803d4e5801a5a235e238f5a4a38dec42e08 else 0) else (if j = 404 then 0x803ff661058c0d7bc36cc3e561a6f192cf5 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 244 orth unbiased (244 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 244 orth unbiased (244 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 244 orth unbiased (244 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 244 orth unbiased (244 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 244 orth unbiased (244 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 244 orth unbiased (244 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 244 orth unbiased (244 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 244 orth unbiased (244 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 244 orth unbiased (244 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 244 orth unbiased (244 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 4 (fun d => checkPair 244 orth unbiased (244 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 244 pass both released edge tests. -/
theorem checked : Rows 244 245 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row244

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
