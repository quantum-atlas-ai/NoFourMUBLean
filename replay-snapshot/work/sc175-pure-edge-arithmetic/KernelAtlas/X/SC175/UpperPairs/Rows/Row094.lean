import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row094
private def orth (j : Nat) : Nat := (if j < 208 then (if j < 147 then (if j < 128 then (if j < 117 then (if j = 99 then 0xcef5c5defd47142fad434afff53148b8961 else 0) else (if j < 124 then (if j = 117 then 0x7f3ff7e73f3af603c58c4c77858b6e4b959 else 0) else (if j = 124 then 0x70fff6d35d53bd512d82527de36fb243540 else 0))) else (if j < 136 then (if j = 128 then 0x88fff60753429962abe330f6f50d446c795 else 0) else (if j < 144 then (if j = 136 then 0xde7b5537b4484eefc8ff45fa64b109ffd0f else 0) else (if j = 144 then 0xe2f42657663c945ffcd1373fb56902d6d72 else 0)))) else (if j < 162 then (if j < 149 then (if j = 147 then 0x7d3ff447696bd46273f738bff3f98446f83 else 0) else (if j < 150 then (if j = 149 then 0xf2b505a910ffcf4edcdc431afeb92ce98c5 else 0) else (if j = 150 then 0x7ac01e4d1d421c7ed0cdec50856cf4e9952 else 0))) else (if j < 163 then (if j = 162 then 0xd4f7b4df4a4c51ffb542583ff3fd02d115d else 0) else (if j < 200 then (if j = 163 then 0x90001e4d3450922e653ce3db8520ecd8124 else 0) else (if j = 200 then 0x6efff6373b5539b2d5934db474639c62945 else 0))))) else (if j < 290 then (if j < 245 then (if j < 210 then (if j = 208 then 0xee35357faa33d65fa8da35f9166ce3ffd1b else 0) else (if j < 230 then (if j = 210 then 0xe62e044574ffcd1e850b66630d3d4fd5c43 else 0) else (if j = 230 then 0xed6c750900ffcede9d2a4f1c2e651de54b7 else 0))) else (if j < 247 then (if j = 245 then 0x85801db56d425acde0f9dd1326a0efd1d7d else 0) else (if j < 287 then (if j = 247 then 0x7f7ff727703c3df20d76347ec407785816b else 0) else (if j = 287 then 0x8e801f58ea3a97fe7d37ed51f634edf44e0 else 0)))) else (if j < 336 then (if j < 302 then (if j = 290 then 0xe53164f4eaf8cc3e659a5392ee452affcca else 0) else (if j < 333 then (if j = 302 then 0x7afff353606716a3bbd9477b03059c68f32 else 0) else (if j = 333 then 0x7580ce90e63f995ec930ffd424ad2cd750b else 0))) else (if j < 344 then (if j < 339 then (if j = 336 then 0x96c01ee143339bae40ede091f728b3eb536 else 0) else (if j = 339 then 0x7d7f04cb6852945363ff33b803459877b6a else 0)) else (if j < 390 then (if j = 344 then 0xe4efa41d27ffcdae41686a1a1d451cf6871 else 0) else (if j = 390 then 0xf272b48cc3ffcf8f0d5f4692ffecfded10c else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 339 then (if j < 327 then (if j = 162 then 0x80001679f6a0e7e5b5fe7b546a323d7d20f else 0) else (if j = 327 then 0x803ffc52566feb10561147d7fb5206c2d7d else 0)) else (if j < 344 then (if j = 339 then 0x80001a01f8989a4751ae86d7ea4e0f7fdc5 else 0) else (if j = 344 then 0x800015ea40496698c2887cd8f8520677a86 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 94 orth unbiased (94 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 10 (fun d => checkPair 94 orth unbiased (94 + (304 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 94 pass both released edge tests. -/
theorem checked : Rows 94 95 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window272
  · exact window288
  · exact window304
end Row094

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
