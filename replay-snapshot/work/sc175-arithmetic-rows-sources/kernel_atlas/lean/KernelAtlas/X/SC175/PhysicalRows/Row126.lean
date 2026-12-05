import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row126

private def orth (j : Nat) : Nat := (if j < 129 then (if j < 48 then (if j < 28 then (if j < 10 then (if j = 3 then 0x88401d48f5e00c848e4ef352ce8ccf6250d else 0) else (if j < 20 then (if j = 10 then 0x7c7fa2b7ff3eb9c4dd86653c5433a03fcfb else 0) else (if j = 20 then 0x1df44e48dd4e3d74157dffd1644b6c628e3 else 0))) else (if j < 37 then (if j < 34 then (if j = 28 then 0x64c01e40daf20d34b5cff2523e217f5e893 else 0) else (if j = 34 then 0x7d3b6377c537b51661984d33e4cfff3f55f else 0)) else (if j < 39 then (if j = 37 then 0x803e4327ff42f6e5257655f883cfdd3c55f else 0) else (if j = 39 then 0x21f75e550b463c945969ffd355d367500b1 else 0)))) else (if j < 81 then (if j < 52 then (if j = 48 then 0x7abff4a97257b8b4a3536ad2a4732b5a77b else 0) else (if j < 74 then (if j = 52 then 0x7fc01dd4cbda11c4fdfddc578e0d415c0e2 else 0) else (if j = 74 then 0xbf95e5940528d7ffd0af04e64f58ef1cc6 else 0))) else (if j < 101 then (if j < 98 then (if j = 81 then 0xc72ae91884a4a0ffd0cf3d0f49143fe0c5 else 0) else (if j = 98 then 0x70fff471477df753436047dad357c25cb2b else 0)) else (if j < 121 then (if j = 101 then 0x1e341f48fc4778044d83d4149473ff578ed else 0) else (if j = 121 then 0x847ff437eb3ef4e4919b6b75c47f9d31577 else 0))))) else (if j < 242 then (if j < 140 then (if j < 133 then (if j = 129 then 0x843ff4754757b68507966559a3cb5d48b60 else 0) else (if j < 137 then (if j = 133 then 0x1971bd81703f116ffd1fe20c171daddf8c5 else 0) else (if j = 137 then 0xb710e0506528faffd36d1cd854e25ebcba else 0))) else (if j < 207 then (if j < 148 then (if j = 140 then 0x19f5ff49193b3983cd9ed68f53cfff6851d else 0) else (if j = 148 then 0x112bfda933530b5ffd62ef10d59da9e4496 else 0)) else (if j < 227 then (if j = 207 then 0x84401dd54bf3c684cdd5ec0dff5d2354127 else 0) else (if j = 227 then 0x4f8efbc9f483df321abf4d1f2dfff6a0af else 0)))) else (if j < 300 then (if j < 257 then (if j < 249 then (if j = 242 then 0x28785f7d3633fa04f93eda905543ff48521 else 0) else (if j = 249 then 0x92f9db9254fc9dfbda2de14a4ed87ffc7d else 0)) else (if j < 285 then (if j = 257 then 0x78fff3a1557cf8c3d74f3c14a4bfa759f8a else 0) else (if j = 285 then 0x773e53a3ff407794159a7df5b42bac2e93e else 0))) else (if j < 356 then (if j < 320 then (if j = 300 then 0x84bff437d42037d629985a75259fd62e150 else 0) else (if j = 320 then 0x723ff403de4cb58301d882f4e46f8b3b514 else 0)) else (if j < 399 then (if j = 356 then 0x87801d6941db0ce5a9c1ddd26e455a4f939 else 0) else (if j = 399 then 0x7bfff367c43737b5ada254f804c7d643119 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 372 then (if j < 365 then (if j = 249 then 0x8000161d77966078fa646b6638d1ef7a5e4 else 0) else (if j = 365 then 0x8000167a21332ef86a6d57e5f6d2618cdfa else 0)) else (if j < 376 then (if j = 372 then 0x800019f5d24562b8a6488e24288d9497173 else 0) else (if j = 376 then 0x80001875589e205ad558745fb8799fae1bf else 0))) else (if j < 399 then (if j < 393 then (if j = 385 then 0x803b800691b0a8563e983f2ef48b56a5508 else 0) else (if j = 393 then 0x803ff9e92a563d333a628d201c4dc27591f else 0)) else (if j < 406 then (if j = 399 then 0x80001a91d96d9d16de467f1f890199995ce else 0) else (if j = 406 then 0x803a87e58bfbc019be1c3fa44e563e61166 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 126 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 126 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 126 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 126 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 126 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 126 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 126 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 126 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 126 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 126 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 126 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 126 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 126 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 126 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 126 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 126 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 126 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 126 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 126 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 126 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 126 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 126 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 126 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 126 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 126 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 126 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 126. -/
theorem checked : Rows 126 127 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row126

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
