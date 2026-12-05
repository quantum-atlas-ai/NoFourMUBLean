import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row196
private def orth (j : Nat) : Nat := (if j < 249 then (if j < 241 then (if j < 219 then (if j = 198 then 0x2339d383ee28d096a3de5fb4f0057393b70 else 0) else (if j < 227 then (if j = 219 then 0x8f801ec8a16fd46d1564e85ed3f14dd5cd3 else 0) else (if j = 227 then 0x9640724fbc437ff55d4d1bba344f7089147 else 0))) else (if j < 242 then (if j = 241 then 0xac001f3495609a1d5126f39594b53aeb8c5 else 0) else (if j < 246 then (if j = 242 then 0x75c095bbde287ff478f5257ec4e3b64e159 else 0) else (if j = 246 then 0x8dc01f9cd46f91ad0d2acde47590e0dc0cd else 0)))) else (if j < 360 then (if j < 334 then (if j = 249 then 0x9fc5938bef51140c21a464af44e94cffcf5 else 0) else (if j < 347 then (if j = 334 then 0xb2d2273d27210154f7764bff1959848750 else 0) else (if j = 347 then 0xaad839bd7664ef41fb44bbff2796a4a7a2 else 0))) else (if j < 363 then (if j = 360 then 0x11f6638fff50502523935af5e305225cfe1 else 0) else (if j < 378 then (if j = 363 then 0x76801343d14bd26e018a5abd837951dcd1d else 0) else (if j = 378 then 0x1476c3abff3a4e3577ee46fc2091688238f else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 378 then (if j < 363 then (if j = 255 then 0x800013324d6a31c6da6e7263d792a651e29 else 0) else (if j = 363 then 0x8000173e008e25457e46905f17ea655aa05 else 0)) else (if j < 402 then (if j = 378 then 0x80001b39dc95a3d5dd4e89a1994e61595a8 else 0) else (if j = 402 then 0x800012274c8e496dcde96c62b8a65085197 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 196 orth unbiased (196 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 4 (fun d => checkPair 196 orth unbiased (196 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 196 pass both released edge tests. -/
theorem checked : Rows 196 197 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row196

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
