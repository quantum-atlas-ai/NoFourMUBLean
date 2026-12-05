import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row312
private def orth (j : Nat) : Nat := (if j < 371 then (if j < 336 then (if j = 325 then 0x787ff3e7d6345895ff5840f8c5ed333efc8 else 0) else (if j < 366 then (if j = 336 then 0xddbffe40e2ed5e3408f4f1d3befcbb628fa else 0) else (if j = 366 then 0xc23d4628a9f595b3cfa92395de511c597ff else 0))) else (if j < 384 then (if j = 371 then 0x70fe0503ff2356954b79317a756123483f9 else 0) else (if j < 401 then (if j = 384 then 0xb67e367464e95ab3a3c82698bffcc26d366 else 0) else (if j = 401 then 0xcebc44148effd584cbe444d79f589c423fa else 0))))
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 312 orth unbiased (312 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 312 orth unbiased (312 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 312 orth unbiased (312 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 312 orth unbiased (312 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 312 orth unbiased (312 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 312 orth unbiased (312 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 312 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 312 313 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row312

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
