import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row258
private def orth (j : Nat) : Nat := (if j < 291 then (if j < 267 then (if j < 265 then (if j = 261 then 0x907df3b9de2932a59fff9915c44f4331725 else 0) else (if j = 265 then 0xe92a8e2104ffd2c49125f00f8d6dd65e89c else 0)) else (if j < 288 then (if j = 267 then 0xe57abffd433f7aa4acecfecfe573b6468db else 0) else (if j = 288 then 0x64801eb9df400dcdcd24ef53854ccef311e else 0))) else (if j < 353 then (if j < 321 then (if j = 291 then 0x867ff2159b50f59557ef5f93a4c7b530b9e else 0) else (if j = 321 then 0xeef49ffd8f38f5c584d2e68db6b3ca36d39 else 0)) else (if j < 354 then (if j = 353 then 0xe6b4effd4c47b62500f6e24db4dff24c941 else 0) else (if j = 354 then 0xd1f6fffd4b4772451131cd9504e7f6530fe else 0))))
private def unbiased (j : Nat) : Nat := (if j = 297 then 0x800018f1c295dcc6d22b9d56fa3d4f7da49 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 258 orth unbiased (258 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 258 orth unbiased (258 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 258 orth unbiased (258 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 258 orth unbiased (258 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 258 orth unbiased (258 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 258 orth unbiased (258 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 258 orth unbiased (258 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 258 orth unbiased (258 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 258 orth unbiased (258 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 6 (fun d => checkPair 258 orth unbiased (258 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 258 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 258 259 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row258

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
