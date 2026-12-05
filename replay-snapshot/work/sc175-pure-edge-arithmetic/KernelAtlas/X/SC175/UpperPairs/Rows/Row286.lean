import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row286
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 389 then (if j < 327 then (if j = 315 then 0x80001b716f2f53d8a393b51a03ad3f8135d else 0) else (if j = 327 then 0x803fff4090ccb88190837fee8d4cc85a993 else 0)) else (if j < 406 then (if j = 389 then 0x803fff9cef31edf54e32dbd0f4d3365f19c else 0) else (if j = 406 then 0x800e9a523373c01ad6b4a42875012489e5e else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 286 orth unbiased (286 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 286 orth unbiased (286 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 286 orth unbiased (286 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 286 orth unbiased (286 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 286 orth unbiased (286 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 286 orth unbiased (286 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 286 orth unbiased (286 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 10 (fun d => checkPair 286 orth unbiased (286 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 286 pass both released edge tests. -/
theorem checked : Rows 286 287 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
end Row286

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
