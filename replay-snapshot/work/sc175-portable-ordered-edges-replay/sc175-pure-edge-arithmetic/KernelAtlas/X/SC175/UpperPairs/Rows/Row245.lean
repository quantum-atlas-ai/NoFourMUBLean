import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row245
private def orth (j : Nat) : Nat := (if j < 294 then (if j < 268 then (if j < 261 then (if j = 259 then 0x9440be111242bf755913ffd2340b7641560 else 0) else (if j < 263 then (if j = 261 then 0xd7c2f3cb1f38ae6fd45ffd2be7da6338c3 else 0) else (if j = 263 then 0x66e0ee8d6fac425bdd4ffcf6ffd0938d21 else 0))) else (if j < 275 then (if j = 268 then 0x87401cb4d070123dc9aec59525262dd58cc else 0) else (if j < 291 then (if j = 275 then 0x75c01d94f9437e25954ef71625436835935 else 0) else (if j = 291 then 0x10b0ae7c77e84f4661bdffd66ced755748e else 0)))) else (if j < 364 then (if j < 312 then (if j = 294 then 0xaf89097ffde00487e42743d0e218e260b2 else 0) else (if j < 359 then (if j = 312 then 0x1e39fe9508ffca0700f4eccf7e72033a4ce else 0) else (if j = 359 then 0x5f401ed98058cb5e910dff9264a11fe90f1 else 0))) else (if j < 381 then (if j < 374 then (if j = 364 then 0x970223abff387a565cfb6b799407ca17592 else 0) else (if j = 374 then 0x72844d390b4c3e353547ffd4c53f224612c else 0)) else (if j < 395 then (if j = 381 then 0x16710e5cfbf9c846197dffce6e0d804e4df else 0) else (if j = 395 then 0x7c801e489b517e951d5df718b3fba13e501 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 381 then (if j = 373 then 0x8000178ade8a148a5d397be6e93dc880989 else 0) else (if j = 381 then 0x800018427d70219735cc6967d70e227761c else 0)) else (if j < 397 then (if j = 386 then 0x803ff33d6eba7078e99aaf9e64add7a69c0 else 0) else (if j < 407 then (if j = 397 then 0x803ff9466da4cf9c3ca87bd9d57f085ee93 else 0) else (if j = 407 then 0x803ff5931d881cfb58ba939e9ce1ef309e0 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 245 orth unbiased (245 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 245 orth unbiased (245 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 245 orth unbiased (245 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 245 orth unbiased (245 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 245 orth unbiased (245 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 245 orth unbiased (245 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 245 orth unbiased (245 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 245 orth unbiased (245 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 245 orth unbiased (245 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 245 orth unbiased (245 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 3 (fun d => checkPair 245 orth unbiased (245 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 245 pass both released edge tests. -/
theorem checked : Rows 245 246 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 3)] (by decide +kernel)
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
end Row245

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
