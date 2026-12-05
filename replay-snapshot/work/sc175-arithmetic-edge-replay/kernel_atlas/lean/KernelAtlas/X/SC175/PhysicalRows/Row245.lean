import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row245

private def orth (j : Nat) : Nat := (if j < 197 then (if j < 151 then (if j < 83 then (if j < 62 then (if j < 57 then (if j = 22 then 0x87c01df4e7497df46180f9962403774e507 else 0) else (if j = 57 then 0x5f06ee487e28a064a04ffd48f350031526 else 0)) else (if j < 72 then (if j = 62 then 0xab55f3c9effcb35ad76f6520ef1994ac86 else 0) else (if j = 72 then 0x68801dd9935f118d4911e712b59d5dd1531 else 0))) else (if j < 104 then (if j < 94 then (if j = 83 then 0xef38f3e4c44ffeb46bff6cd8421ff327bb1 else 0) else (if j = 94 then 0x7a801dd1326a0efd1d7ddb56d425acde0f9 else 0)) else (if j < 105 then (if j = 104 then 0x87401e311a5a537e6521d74d85ce30ca0ff else 0) else (if j < 122 then (if j = 105 then 0xa24023dbdc24fab6f93353b9c4e3ff1f164 else 0) else (if j = 122 then 0xa4432eb0eb48f9f50166d617f363ff43544 else 0))))) else (if j < 168 then (if j < 158 then (if j < 157 then (if j = 151 then 0x6dc01e153d560ddea95fe3d285858de7cbc else 0) else (if j = 157 then 0xfdf4f43cd67fbe62eb7d3f5712efff49bb2 else 0)) else (if j < 166 then (if j = 158 then 0x98801eb12830fd052151ead2e457d63c54b else 0) else (if j = 166 then 0x22eda343b9cc8017ba566db3be09b535104 else 0))) else (if j < 182 then (if j < 180 then (if j = 168 then 0xef3403f8bb707c9473a14d1633cf8c3b3ff else 0) else (if j = 180 then 0xcf3e053909263b656fff9e5782973426f9b else 0)) else (if j < 184 then (if j = 182 then 0xdcf6d39508523ba5c7a16812d4b74b2efff else 0) else (if j < 193 then (if j = 184 then 0x908012dff3383b95b1516b7bc413dd29910 else 0) else (if j = 193 then 0x15ea4d58ddde4b46460fffd2fda0ff51526 else 0)))))) else (if j < 268 then (if j < 224 then (if j < 213 then (if j < 211 then (if j = 197 then 0x8880c3ffff4d3753b56c86f833b78d23959 else 0) else (if j = 211 then 0xabc322a7f438f9d701234cbcd3b7ff34544 else 0)) else (if j < 222 then (if j = 213 then 0x3972b0075de41089b19e6af7bc01bc4f0e1 else 0) else (if j = 222 then 0x8000d4e3ff38f8e47d398676451385061a2 else 0))) else (if j < 259 then (if j < 228 then (if j = 224 then 0xec7e04c4b752bee43fd0691682b7533d7ff else 0) else (if j = 228 then 0x37f08007b0f650189d4e61ba9d3993414eb else 0)) else (if j < 261 then (if j = 259 then 0x9440be111242bf755913ffd2340b7641560 else 0) else (if j < 263 then (if j = 261 then 0xd7c2f3cb1f38ae6fd45ffd2be7da6338c3 else 0) else (if j = 263 then 0x66e0ee8d6fac425bdd4ffcf6ffd0938d21 else 0))))) else (if j < 359 then (if j < 291 then (if j < 275 then (if j = 268 then 0x87401cb4d070123dc9aec59525262dd58cc else 0) else (if j = 275 then 0x75c01d94f9437e25954ef71625436835935 else 0)) else (if j < 294 then (if j = 291 then 0x10b0ae7c77e84f4661bdffd66ced755748e else 0) else (if j < 312 then (if j = 294 then 0xaf89097ffde00487e42743d0e218e260b2 else 0) else (if j = 312 then 0x1e39fe9508ffca0700f4eccf7e72033a4ce else 0)))) else (if j < 374 then (if j < 364 then (if j = 359 then 0x5f401ed98058cb5e910dff9264a11fe90f1 else 0) else (if j = 364 then 0x970223abff387a565cfb6b799407ca17592 else 0)) else (if j < 381 then (if j = 374 then 0x72844d390b4c3e353547ffd4c53f224612c else 0) else (if j < 395 then (if j = 381 then 0x16710e5cfbf9c846197dffce6e0d804e4df else 0) else (if j = 395 then 0x7c801e489b517e951d5df718b3fba13e501 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 381 then (if j = 373 then 0x8000178ade8a148a5d397be6e93dc880989 else 0) else (if j = 381 then 0x800018427d70219735cc6967d70e227761c else 0)) else (if j < 397 then (if j = 386 then 0x803ff33d6eba7078e99aaf9e64add7a69c0 else 0) else (if j < 407 then (if j = 397 then 0x803ff9466da4cf9c3ca87bd9d57f085ee93 else 0) else (if j = 407 then 0x803ff5931d881cfb58ba939e9ce1ef309e0 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 245 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 245 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 245 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 245 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 245 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 245 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 245 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 245 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 245 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 245 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 245 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 245 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 245 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 245 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 245 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 245 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 245 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 245 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 245 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 245 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 245 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 245 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 245 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 245 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 245 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 245 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 245. -/
theorem checked : Rows 245 246 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row245

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
