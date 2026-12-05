import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row296
private def orth (j : Nat) : Nat := (if j < 372 then (if j = 300 then 0x89bff5b73f2b7dc6d91553b656b3882e161 else 0) else (if j = 372 then 0x7cbed31d3b4e3c1417ff5913533bff3b3af else 0))
private def unbiased (j : Nat) : Nat := (if j < 406 then (if j = 365 then 0x8000169e2c4929b82e6458e356a65186656 else 0) else (if j = 406 then 0x803ca6d575ffcbb979be425deffe2c431e2 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 296 orth unbiased (296 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 296 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 296 297 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
end Row296

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
