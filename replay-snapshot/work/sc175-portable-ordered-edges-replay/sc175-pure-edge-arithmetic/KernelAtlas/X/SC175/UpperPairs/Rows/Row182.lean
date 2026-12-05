import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row182
private def orth (j : Nat) : Nat := (if j < 251 then (if j < 237 then (if j < 208 then (if j = 191 then 0x703ffde18be11c361031fbce5de97a3b14a else 0) else (if j < 229 then (if j = 208 then 0x90fff6bd4ad9d90e6c7535169d68cef25d2 else 0) else (if j = 229 then 0x383574f129cc5723e3ff4d554ff8f255f2f else 0))) else (if j < 245 then (if j = 237 then 0x64001483ae509692e7ce4bb8588d062db6e else 0) else (if j < 250 then (if j = 245 then 0x2376d6812d4b74b2efff39508523ba5c7a1 else 0) else (if j = 250 then 0x39435433ff5a10429be33e37ca09660bf75 else 0)))) else (if j < 302 then (if j < 266 then (if j = 251 then 0x3bb935bce1d618335fff3dda8eecce5378c else 0) else (if j < 287 then (if j = 266 then 0x7b4013bfad3cd2d59bdd40fd25850d3a3d5 else 0) else (if j = 287 then 0x10f25514f44d7b537bff0e1637738e46fdf else 0))) else (if j < 339 then (if j < 336 then (if j = 302 then 0x2f33f3fd69cd94b463ff5190cfa53d52341 else 0) else (if j = 336 then 0x107184f128447933ebff28d06737c44b39a else 0)) else (if j < 388 then (if j = 339 then 0x2fb574f94cd59223ffff39d18f595457b79 else 0) else (if j = 388 then 0x7ac0152fae3b1533cbd63bbd073ce543b81 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 394 then (if j = 385 then 0x800010cabcbc4719176b6e1a68262f8ce37 else 0) else (if j < 401 then (if j = 394 then 0x80001716c463da29120358e725ca0c91667 else 0) else (if j = 401 then 0x803ff6492ac66d97916e5973f077185f6ab else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 182 orth unbiased (182 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 2 (fun d => checkPair 182 orth unbiased (182 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 182 pass both released edge tests. -/
theorem checked : Rows 182 183 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 2)] (by decide +kernel)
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
end Row182

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
