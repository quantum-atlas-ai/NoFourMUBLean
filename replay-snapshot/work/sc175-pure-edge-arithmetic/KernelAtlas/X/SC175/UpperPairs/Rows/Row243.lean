import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row243
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 338 then (if j < 327 then (if j = 326 then 0x80001afa8c6e974655f36756f826c49a5bd else 0) else (if j = 327 then 0x803c7c12e7e6401608f94ac52ceb679917e else 0)) else (if j < 385 then (if j = 338 then 0x80001730e846e1dd1ace558b96d6b2d5634 else 0) else (if j < 392 then (if j = 385 then 0x803b8526add14014c792454a9c42337ff00 else 0) else (if j = 392 then 0x80001ce1a8429de3376a81e02651d3a3a01 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 243 orth unbiased (243 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 243 orth unbiased (243 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 243 orth unbiased (243 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 243 orth unbiased (243 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 243 orth unbiased (243 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 243 orth unbiased (243 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 243 orth unbiased (243 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 243 orth unbiased (243 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 243 orth unbiased (243 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 243 orth unbiased (243 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 5 (fun d => checkPair 243 orth unbiased (243 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 243 pass both released edge tests. -/
theorem checked : Rows 243 244 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 5)] (by decide +kernel)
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
end Row243

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
