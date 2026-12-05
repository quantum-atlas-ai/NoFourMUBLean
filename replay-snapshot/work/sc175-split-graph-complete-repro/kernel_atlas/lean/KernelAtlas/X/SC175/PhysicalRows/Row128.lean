import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row128

private def orth (j : Nat) : Nat := (if j < 168 then (if j < 94 then (if j < 70 then (if j < 22 then (if j < 12 then (if j = 6 then 0x89fff4a935597b6343b623d666db685d778 else 0) else (if j = 12 then 0x843ff5b0cf4dff333fcd1b5975cf8c49fd7 else 0)) else (if j < 45 then (if j = 22 then 0x84406eed4ac81fa6105dedcb5ffd4453504 else 0) else (if j = 45 then 0xfffb76696dde57bfc0144551ffac6efc182 else 0))) else (if j < 72 then (if j < 71 then (if j = 70 then 0xe47e550637d352ee846c57d37f84c8ffcc2 else 0) else (if j = 71 then 0xe034e5d616d5937e644f54528ffcdae7510 else 0)) else (if j < 83 then (if j = 72 then 0x7b7ff3cf87545574afb45f3796813f2c37c else 0) else (if j = 83 then 0xd4b7f41d47cc164483ff5c540f34fd48f62 else 0)))) else (if j < 145 then (if j < 118 then (if j < 104 then (if j = 94 then 0x777ff30f6f50d446c79560753429962abe3 else 0) else (if j = 104 then 0x79fff403c93910563fbf45bc84216434be4 else 0)) else (if j < 122 then (if j = 118 then 0x7e7ff3e920473eb463c82d54b6c3a53f3af else 0) else (if j = 122 then 0xb4c01fd4d8cf1c55a8c8d9ce1f40a26c594 else 0))) else (if j < 157 then (if j < 151 then (if j = 145 then 0x817ff495484979c437c54550d58fbe50f7a else 0) else (if j = 151 then 0x78fff303c14d913587d45737c6896c133cd else 0)) else (if j < 158 then (if j = 157 then 0xdff5f48525d5d8836fff4191af4d0565b72 else 0) else (if j = 158 then 0xa1c01f7959c4d886489ce68b1e190b5eda9 else 0))))) else (if j < 271 then (if j < 225 then (if j < 182 then (if j < 180 then (if j = 168 then 0xdbb694252cde95040fff43d20ec11f4e3cb else 0) else (if j = 180 then 0xc2b9e36d88ca11358bff6d90af714436f45 else 0)) else (if j < 224 then (if j = 182 then 0xd27992ed6ee39254c3f454907dd9473afff else 0) else (if j = 224 then 0xcc37a4355ad011451bff4f8f1fc1514ef56 else 0))) else (if j < 268 then (if j < 259 then (if j = 225 then 0x853ff20d4462bea4ab9b1a5769ab464b345 else 0) else (if j = 259 then 0x96415ffd66d598f61c2ff1ca0ed5274bd8e else 0)) else (if j < 270 then (if j = 268 then 0x7c3d22ef5f4754d7e7845c7593658037bff else 0) else (if j = 270 then 0x843ff61123437b33bbab3b1613dfa54abec else 0)))) else (if j < 297 then (if j < 288 then (if j < 275 then (if j = 271 then 0x80fff41faf3613a58bd74dbe549d02463a4 else 0) else (if j = 275 then 0x7b401da567c59d26f08ce50e7e9d7743559 else 0)) else (if j < 292 then (if j = 288 then 0xe575d605fad15a6e640148591fc49ffa0d5 else 0) else (if j = 292 then 0xcdf9956a73c4507d88b86ed1fffd04d9cbd else 0))) else (if j < 373 then (if j < 304 then (if j = 297 then 0x7dfff3336143d4d707b65b3a7379284abbd else 0) else (if j = 304 then 0x8b3ff1f57d5abc14a3b328d099d76352f30 else 0)) else (if j < 374 then (if j = 373 then 0xc73c83698bd25254bbff600c4f716443b6d else 0) else (if j = 374 then 0x74808f1542d91e85a444ffccdefd623f117 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j = 297 then 0x800016de09a5a7b615aa969b478e42799e7 else 0) else (if j < 405 then (if j = 374 then 0x80001949bd6d1b38da546e2594fa1585e86 else 0) else (if j = 405 then 0x803d63ed579aa64387ffbf9f78018d5462d else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 128 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 128 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 128 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 128 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 128 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 128 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 128 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 128 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 128 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 128 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 128 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 128 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 128 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 128 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 128 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 128 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 128 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 128 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 128 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 128 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 128 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 128 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 128 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 128 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 128 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 128 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 128. -/
theorem checked : Rows 128 129 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row128

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
