import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row171
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 394 then (if j < 338 then (if j = 326 then 0x80001b37788651d345b492369a45b424977 else 0) else (if j < 389 then (if j = 338 then 0x80001a01b84915791b077faa9a05d64ddcb else 0) else (if j = 389 then 0x803fffe05e1f2ec7a659c05f97db7d278f5 else 0))) else (if j < 405 then (if j < 404 then (if j = 394 then 0x8000175ae38a59d7fd8294643942345319c else 0) else (if j = 404 then 0x803c548eba00644fe9e459a3fce7761b53f else 0)) else (if j < 406 then (if j = 405 then 0x80394c6001d3cb43cff1d6b088a5ae3e4cf else 0) else (if j = 406 then 0x800958c5faa1801bb2638c2b17358079dec else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 171 orth unbiased (171 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 13 (fun d => checkPair 171 orth unbiased (171 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 171 pass both released edge tests. -/
theorem checked : Rows 171 172 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row171

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
