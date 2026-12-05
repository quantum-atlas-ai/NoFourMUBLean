import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row264

private def orth (j : Nat) : Nat := (if j < 148 then (if j < 101 then (if j < 74 then (if j < 48 then (if j < 20 then (if j = 8 then 0x11f613df6b8a58816794387ff500fe44bcf else 0) else (if j = 20 then 0x5e40168f3146fdd3416332b7435f6b70dbd else 0)) else (if j < 61 then (if j = 48 then 0xf6b0831d73f448fffd6867924e4992f384a else 0) else (if j = 61 then 0x7d801ef18041560fc06ed694063c46f49bf else 0))) else (if j < 89 then (if j < 81 then (if j = 74 then 0x5c42756b235c11cffcf84b3c942130d7575 else 0) else (if j = 81 then 0x76c015cb775651dff8a23ef8d4dd13f495c else 0)) else (if j < 98 then (if j = 89 then 0x1f78a3b3566a95e2e3ff37fa6291af6ff68 else 0) else (if j = 98 then 0xe3b7e48170ffd00ff0744d201ed52ce0868 else 0)))) else (if j < 137 then (if j < 129 then (if j < 108 then (if j = 101 then 0x51c017835b4ffba15d7453baf30fec4e51a else 0) else (if j = 108 then 0x7f801fb8fe42523fc0f8f79384c8c9f810e else 0)) else (if j < 133 then (if j = 129 then 0xef2f73d566f80aaffd1d579abde964f6c3e else 0) else (if j = 133 then 0x6d8435d70647955ffd143f7ea5613dca55b else 0))) else (if j < 143 then (if j < 140 then (if j = 137 then 0x6c82952737640dcffd154afcf3ed7ad952b else 0) else (if j = 140 then 0x4c02b6fb644f3ec0cd83463ff28fa358941 else 0)) else (if j < 146 then (if j = 143 then 0x81801fa9663692dfb0bee096c65c3ff9d55 else 0) else (if j = 146 then 0x62801f099a500c0f64ccd55dc5a03ee09a8 else 0))))) else (if j < 246 then (if j < 219 then (if j < 198 then (if j < 153 then (if j = 148 then 0x8a8015a74855912fdcf13bf8756964eb91e else 0) else (if j = 153 then 0x2377e6174b6bd7a077e921bab5b12150fff else 0)) else (if j < 216 then (if j = 198 then 0x34bef4ff2a489b7303ff33b3b3916c8e76d else 0) else (if j = 216 then 0xeb7304ed61e84baffd0a45578e6d89e84ae else 0))) else (if j < 241 then (if j < 227 then (if j = 219 then 0x59c07f296b4ecc1ffcd0eb9e043074e0571 else 0) else (if j = 227 then 0x570015d32d5b3be1f5b84dfa328f826e149 else 0)) else (if j < 242 then (if j = 241 then 0x79001ee55041947fb4beef53f540a4e856e else 0) else (if j = 242 then 0x3d43b8cb5b39fc51e14f487ff377ba3ad5d else 0)))) else (if j < 334 then (if j < 257 then (if j < 249 then (if j = 246 then 0x58c33f31ae464bffa0c7cfe415a801e298b else 0) else (if j = 249 then 0x7f00143f5b5591afb53752f994a93df00f4 else 0)) else (if j < 317 then (if j = 257 then 0xe4b773cda0fe0c7ffcaf625f1ded81ddc13 else 0) else (if j = 317 then 0xfa2e73bd0cf70d7ffd544fd01f892afacc9 else 0))) else (if j < 363 then (if j < 347 then (if j = 334 then 0x1c7243b7328a5a02b76a40fff4257a50f39 else 0) else (if j = 347 then 0x1db2a4f34d78186117cb2e7ff4b14551b91 else 0)) else (if j < 398 then (if j = 363 then 0x5a0704f6d45c938fdd4d51fff45d65b7d5f else 0) else (if j = 398 then 0x8fc0ef58f24d18cffc78e68f851cd3fe55b else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 372 then (if j < 363 then (if j = 255 then 0x80001411ef713126da8072d7b856d779de8 else 0) else (if j < 365 then (if j = 363 then 0x800016be598ce603da6f914cb94a1598a27 else 0) else (if j = 365 then 0x803ff36dfd2bea586bba49d73b6453d72df else 0))) else (if j < 401 then (if j = 372 then 0x8000194152292f06832b8e10c751e38a2dd else 0) else (if j < 402 then (if j = 401 then 0x803ff6654f9c23b3af8267151b51c5bed7e else 0) else (if j = 402 then 0x800012e35092478dbdc96e9ed8f6408fd9d else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 264 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 264 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 264 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 264 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 264 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 264 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 264 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 264 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 264 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 264 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 264 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 264 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 264 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 264 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 264 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 264 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 264 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 264 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 264 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 264 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 264 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 264 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 264 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 264 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 264 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 264 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 264. -/
theorem checked : Rows 264 265 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row264

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
