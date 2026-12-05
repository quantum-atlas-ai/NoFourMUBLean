import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row097
private def orth (j : Nat) : Nat := (if j < 211 then (if j < 168 then (if j < 118 then (if j < 105 then (if j = 100 then 0x26f894b0ee7d3cb2e37038596297ff58f82 else 0) else (if j < 111 then (if j = 105 then 0x8f7edd6d6b5dc7bffd49f89095658be589b else 0) else (if j = 111 then 0x243945f8f258bff27f916a98d0bbc860f50 else 0))) else (if j < 145 then (if j = 118 then 0x2f3b3e21004c7ff39164f0d5d45fcf4acce else 0) else (if j < 157 then (if j = 145 then 0x2e3aae1d1445bfb3b965e11192dbff5bd3f else 0) else (if j = 157 then 0x833dfcb936d947d51675ffd03da4c168534 else 0)))) else (if j < 184 then (if j < 172 then (if j = 168 then 0x8d7ffd30f6dc0b74e25ef0529df10f698e4 else 0) else (if j < 182 then (if j = 172 then 0x72401327f949fcc3b15e54bdb36ff0458f2 else 0) else (if j = 182 then 0x8afffcbd25d98f2595eed553bd4d8a6b8e4 else 0))) else (if j < 197 then (if j = 184 then 0x947ffc413a6a0d5f5563d910d619f1da4ae else 0) else (if j < 203 then (if j = 197 then 0x8c7ffc54eb798d5e9d9ec993f4825bd48ce else 0) else (if j = 203 then 0xe3474d8dd4fbff39bcb69d6a16fd8457a7 else 0))))) else (if j < 288 then (if j < 225 then (if j < 222 then (if j = 211 then 0x863ffcf1a2614cff4cfcef0df6219ed6ce4 else 0) else (if j < 224 then (if j = 222 then 0x9a7ffda52169453f9d97dc556395ddf709b else 0) else (if j = 224 then 0x7d7ffdcd44e8c4556a07ef0eceed3853517 else 0))) else (if j < 265 then (if j = 225 then 0x31f6ac793a4d3ff4b947fd93357b2f4e112 else 0) else (if j < 270 then (if j = 265 then 0x2cbf54acff82bff2473c23d523afef633b9 else 0) else (if j = 270 then 0x3ebd5dbcde5b7ff2fd88ef9732f3b661cd6 else 0)))) else (if j < 322 then (if j < 292 then (if j = 288 then 0x3985e56fff30fc73793d7c7484c3d71596a else 0) else (if j < 304 then (if j = 292 then 0x4d81a4cfff453c61f1788efa042b85274f9 else 0) else (if j = 304 then 0x29791de9582ffff43164ef4df4ffad4f13c else 0))) else (if j < 330 then (if j = 322 then 0x4c439407ff393d63ed4b79b943f3d826d18 else 0) else (if j < 364 then (if j = 330 then 0x903ffdc54e61899f7943e84ec4e20fe14a7 else 0) else (if j = 364 then 0x8ffffd619a5ecc2ec520df91e4b995eb4f5 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 373 then (if j = 304 then 0x8000171abc6c183a51b8512a172a169e5c2 else 0) else (if j < 379 then (if j = 373 then 0x8000156ed760a24a958351a9855e7a9d9dc else 0) else (if j = 379 then 0x803ff68ac2367d9994853b6d936bb09e936 else 0))) else (if j < 403 then (if j = 385 then 0x800015f69a7c0d88c6f06d5ed5b251a0a1f else 0) else (if j < 406 then (if j = 403 then 0x800018c3288e5bf26e1561697809f873e1b else 0) else (if j = 406 then 0x8000177dd6b14d9b31e1625d87c1e2b1a06 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 97 orth unbiased (97 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 7 (fun d => checkPair 97 orth unbiased (97 + (304 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 97 pass both released edge tests. -/
theorem checked : Rows 97 98 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window256
  · exact window272
  · exact window288
  · exact window304
end Row097

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
