import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row317
private def orth (j : Nat) : Nat := (if j = 369 then 0x3672e6110bfc535552f843d6cbcd6b49fff else 0)
private def unbiased (j : Nat) : Nat := (if j < 380 then (if j < 333 then (if j < 332 then (if j = 330 then 0x803ff819d9a1932b259f706ea9b954675f5 else 0) else (if j = 332 then 0x8000164145b3a366e26f565b2972279be03 else 0)) else (if j < 348 then (if j = 333 then 0x803d38653e551a2f9dcb3a21b611b3ffdc7 else 0) else (if j < 374 then (if j = 348 then 0x803d167fe34422f71d7977bff940f0800e2 else 0) else (if j = 374 then 0x803ffa312257e6770acaa3214c5950838ec else 0)))) else (if j < 389 then (if j < 385 then (if j = 380 then 0x8000158a9f5ba6f985c2626388566498165 else 0) else (if j < 386 then (if j = 385 then 0x803e4751df79cd7643ff2e6f15cd359435e else 0) else (if j = 386 then 0x803ff59584aae19bc96145686c34e2b8197 else 0))) else (if j < 397 then (if j = 389 then 0x803ff798dee5e33705b152297f78c8bc48a else 0) else (if j < 406 then (if j = 397 then 0x803ffa22362a201cfd5ab5dbb9f18ec9c3c else 0) else (if j = 406 then 0x803ff782cd6ed1e8de43545aeb6df2b3169 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 317 orth unbiased (317 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 317 orth unbiased (317 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 317 orth unbiased (317 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 317 orth unbiased (317 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 317 orth unbiased (317 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 11 (fun d => checkPair 317 orth unbiased (317 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 317 pass both released edge tests. -/
theorem checked : Rows 317 318 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row317

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
