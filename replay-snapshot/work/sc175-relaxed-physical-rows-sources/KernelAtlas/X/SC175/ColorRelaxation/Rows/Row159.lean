import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row159
private def orth (j : Nat) : Nat := (if j < 257 then (if j < 216 then (if j < 173 then (if j = 167 then 0xcd4bde142c5423b31bffe18fd4e4d876b92 else 0) else (if j < 207 then (if j = 173 then 0x70801fdccf43589f30d8f4136500b7fb118 else 0) else (if j = 207 then 0xef563d507fa8f4f89454d11cffd04ee8f3 else 0))) else (if j < 241 then (if j < 232 then (if j = 216 then 0x807e247f2a551a0313ff39fa13619c73737 else 0) else (if j = 232 then 0x2df4253f0f5615bfd4f94afff4f514c197f else 0)) else (if j < 244 then (if j = 241 then 0x833ff71b464379c391673a79047b495e1a7 else 0) else (if j = 244 then 0x1c7505131d459abffcdf3afc56b909d9933 else 0)))) else (if j < 343 then (if j < 262 then (if j = 257 then 0x777f944f6a5a5b01abff3dfa943d086bf9a else 0) else (if j < 293 then (if j = 262 then 0x1f79648b7e50d6ef88cc45b655e904ffd07 else 0) else (if j = 293 then 0x2bb8f4073955d52ffd1d45fcf5a15bdb8e9 else 0))) else (if j < 356 then (if j < 346 then (if j = 343 then 0x81c01ee101481c4ea8baeb8d3574e6fc54b else 0) else (if j = 346 then 0x81001ea90c4f961ec0faee156490fce3544 else 0)) else (if j < 362 then (if j = 356 then 0x1231b3f10dfe103ee5435cd46e58f0ffcc1 else 0) else (if j = 362 then 0x4bc0bfe9712f9a1f5062e056e72001f0587 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j = 379 then 0x800018db2805a00d6d3271dec94e057b20a else 0) else (if j < 401 then (if j = 398 then 0x800018917292d9cc4d708e1399219fa7a0a else 0) else (if j = 401 then 0x803a58e001c822e8067883e7469906806cf else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 159 orth unbiased (159 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 9 (fun d => checkPair 159 orth unbiased (159 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 159 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 159 160 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row159

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
