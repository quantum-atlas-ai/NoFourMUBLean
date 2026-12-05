import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row211

private def orth (j : Nat) : Nat := (if j < 191 then (if j < 109 then (if j < 43 then (if j < 25 then (if j < 16 then (if j = 14 then 0x7a7ff5c88ccdd47d4235500fee6d10ed163 else 0) else (if j = 16 then 0x30b983dbff538e1de9614f79f3f164f9cdc else 0)) else (if j < 35 then (if j = 25 then 0x708014bfcf433dc35d433cfa83bbea62d02 else 0) else (if j = 35 then 0x1833e42bc8718f535b9e403ff3357145bae else 0))) else (if j < 77 then (if j < 58 then (if j = 43 then 0x26361523ff47921d65224fb933d10ef395f else 0) else (if j = 58 then 0x84bff5b4d9d810dd020d6c952ce921f04e0 else 0)) else (if j < 97 then (if j = 77 then 0x8d7fff107a69d21df57ded9e539d44e1cb4 else 0) else (if j = 97 then 0x7a3ffef0df6219ed6ce4cf1a2614cff4cfc else 0)))) else (if j < 163 then (if j < 150 then (if j < 149 then (if j = 109 then 0x2a370403dc4011deb15b4fbff38126e1937 else 0) else (if j = 149 then 0x7b5640bff3e50e493d43c3d718d587a395 else 0)) else (if j < 155 then (if j = 150 then 0x4d42a52fc5337ff485031dfde3fb9464d86 else 0) else (if j = 155 then 0x8cffff68c35dd54d753ce09c95c8f1e7cb2 else 0))) else (if j < 177 then (if j < 169 then (if j = 163 then 0x49c12277ae45fff4ad74227a83cf8189137 else 0) else (if j = 169 then 0x763ec5ac51e454ed960057515e1cdcffd2b else 0)) else (if j < 190 then (if j = 177 then 0x8c7ffe24e363d69d3d4de4dcd4b531d20fa else 0) else (if j = 190 then 0x2778c427ff3a92ae4553463af4f520f7cfe else 0))))) else (if j < 290 then (if j < 245 then (if j < 230 then (if j < 210 then (if j = 191 then 0x8d3fffa86355198e5532fb13444531fa0b6 else 0) else (if j = 210 then 0x1c772457e5681063e7674e36f4611a4a3ff else 0)) else (if j < 235 then (if j = 230 then 0x1e7cd337ff5c4de52f9a5678e1f9725b7bd else 0) else (if j = 235 then 0x7cfff648dfde14dd357d5a5ddd711ed20f7 else 0))) else (if j < 287 then (if j < 279 then (if j = 245 then 0x544324cbcd3b7ff345442a7f438f9d70123 else 0) else (if j = 279 then 0x8e7ffef0f773cddc558bd265658517cb8bc else 0)) else (if j < 289 then (if j = 287 then 0x5e4014ffd1287c749d61287d452f7e66d27 else 0) else (if j = 289 then 0x3ff6b437f15b4f6c897d60b0f47963ffcf0 else 0)))) else (if j < 344 then (if j < 325 then (if j < 299 then (if j = 290 then 0x263b72efcf830da47772527ff2ad9f3539a else 0) else (if j = 299 then 0x35b42493eb4614ecb95e53f105a517ffd22 else 0)) else (if j < 336 then (if j = 325 then 0x357a639bff504fddcd6a61fa02ed30f5519 else 0) else (if j = 336 then 0x6b4035c7d82abdc3855031fff46bb159d09 else 0))) else (if j < 371 then (if j < 358 then (if j = 344 then 0x237cd2bfff871013af4b543f347521243ef else 0) else (if j = 358 then 0x80fd6f34ad5b985d7934d75645d904ffcc6 else 0)) else (if j < 384 then (if j = 371 then 0x33bbc3b7ca548deefd5a50fff31d7fe00f8 else 0) else (if j = 384 then 0x723ff6447bd6d65df5b63e185ec513da556 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 390 then (if j = 333 then 0x80001cc93ca613a709fdb49dd775e1689f2 else 0) else (if j = 390 then 0x80001a41a6c120d748e6865f19ba4a6b590 else 0)) else (if j < 394 then (if j = 392 then 0x80376afc016c2427b7616826e69ae22c6b9 else 0) else (if j < 407 then (if j = 394 then 0x800016db138b1ad695b96ba7983e3057a3b else 0) else (if j = 407 then 0x803abf69b2991d68e401f763e429fe425d4 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 211 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 211 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 211 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 211 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 211 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 211 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 211 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 211 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 211 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 211 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 211 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 211 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 211 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 211 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 211 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 211 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 211 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 211 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 211 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 211 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 211 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 211 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 211 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 211 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 211 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 211 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 211. -/
theorem checked : Rows 211 212 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row211

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
