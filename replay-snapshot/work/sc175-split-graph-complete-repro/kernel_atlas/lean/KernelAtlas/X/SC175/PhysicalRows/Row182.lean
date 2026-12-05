import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row182

private def orth (j : Nat) : Nat := (if j < 160 then (if j < 84 then (if j < 31 then (if j < 2 then (if j = 0 then 0x27b5844135da145443ff4ad46f011c423ab else 0) else (if j < 25 then (if j = 2 then 0x56005453ff3dd1c387f9313c88151a23fc6 else 0) else (if j = 25 then 0x1632c6f8eb34b9743be13c13e433ff3ffc9 else 0))) else (if j < 77 then (if j < 67 then (if j = 31 then 0x823e85bdf5d4d02e84a65910affcdee212d else 0) else (if j = 67 then 0x5b801347d44f0f74e7ef477b46e55a1e7a3 else 0)) else (if j < 78 then (if j = 77 then 0x71fe9d152bdae4761858e9903ffd6b480cd else 0) else (if j = 78 then 0x7d7ff65ddfda4e6de4c349113f0515e156d else 0)))) else (if j < 144 then (if j < 128 then (if j < 97 then (if j = 84 then 0x3ef815d509c8d6b3d3ff34d6df6d1363b45 else 0) else (if j = 97 then 0x757ffd553bd4d8a6b8e4cbd25d98f2595ee else 0)) else (if j < 136 then (if j = 128 then 0x2df9954907dd9473afff2ed6ee39254c3f4 else 0) else (if j = 136 then 0x81fff69195e0937ec05f39d31f88d1ec984 else 0))) else (if j < 150 then (if j < 147 then (if j = 144 then 0x84fff6e921d8145ed4cc484f3ce4f4d8a5d else 0) else (if j = 147 then 0x227363e960d650d503ff48109e7d8042fad else 0)) else (if j < 155 then (if j = 150 then 0x17f804e8e853ba939fff16d686bfbf5178a else 0) else (if j = 155 then 0x7c7ffcbd37cfa17604c4dcd1ae713b5b92e else 0))))) else (if j < 250 then (if j < 208 then (if j < 177 then (if j < 163 then (if j = 160 then 0x6182f46bc13fd2e51fb1367886195b2ffff else 0) else (if j = 163 then 0x28f6c7b50f4775838fac301923ef824cbff else 0)) else (if j < 191 then (if j = 177 then 0x7bbffe612ddce0355071e68dafa4f95e132 else 0) else (if j = 191 then 0x703ffde18be11c361031fbce5de97a3b14a else 0))) else (if j < 237 then (if j < 229 then (if j = 208 then 0x90fff6bd4ad9d90e6c7535169d68cef25d2 else 0) else (if j = 229 then 0x383574f129cc5723e3ff4d554ff8f255f2f else 0)) else (if j < 245 then (if j = 237 then 0x64001483ae509692e7ce4bb8588d062db6e else 0) else (if j = 245 then 0x2376d6812d4b74b2efff39508523ba5c7a1 else 0)))) else (if j < 302 then (if j < 266 then (if j < 251 then (if j = 250 then 0x39435433ff5a10429be33e37ca09660bf75 else 0) else (if j = 251 then 0x3bb935bce1d618335fff3dda8eecce5378c else 0)) else (if j < 287 then (if j = 266 then 0x7b4013bfad3cd2d59bdd40fd25850d3a3d5 else 0) else (if j = 287 then 0x10f25514f44d7b537bff0e1637738e46fdf else 0))) else (if j < 339 then (if j < 336 then (if j = 302 then 0x2f33f3fd69cd94b463ff5190cfa53d52341 else 0) else (if j = 336 then 0x107184f128447933ebff28d06737c44b39a else 0)) else (if j < 388 then (if j = 339 then 0x2fb574f94cd59223ffff39d18f595457b79 else 0) else (if j = 388 then 0x7ac0152fae3b1533cbd63bbd073ce543b81 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 394 then (if j = 385 then 0x800010cabcbc4719176b6e1a68262f8ce37 else 0) else (if j < 401 then (if j = 394 then 0x80001716c463da29120358e725ca0c91667 else 0) else (if j = 401 then 0x803ff6492ac66d97916e5973f077185f6ab else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 182 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 182 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 182 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 182 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 182 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 182 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 182 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 182 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 182 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 182 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 182 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 182 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 182 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 182 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 182 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 182 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 182 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 182 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 182 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 182 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 182 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 182 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 182 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 182 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 182 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 182 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 182. -/
theorem checked : Rows 182 183 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row182

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
