import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row211
private def orth (j : Nat) : Nat := (if j < 299 then (if j < 279 then (if j < 235 then (if j = 230 then 0x1e7cd337ff5c4de52f9a5678e1f9725b7bd else 0) else (if j < 245 then (if j = 235 then 0x7cfff648dfde14dd357d5a5ddd711ed20f7 else 0) else (if j = 245 then 0x544324cbcd3b7ff345442a7f438f9d70123 else 0))) else (if j < 289 then (if j < 287 then (if j = 279 then 0x8e7ffef0f773cddc558bd265658517cb8bc else 0) else (if j = 287 then 0x5e4014ffd1287c749d61287d452f7e66d27 else 0)) else (if j < 290 then (if j = 289 then 0x3ff6b437f15b4f6c897d60b0f47963ffcf0 else 0) else (if j = 290 then 0x263b72efcf830da47772527ff2ad9f3539a else 0)))) else (if j < 344 then (if j < 325 then (if j = 299 then 0x35b42493eb4614ecb95e53f105a517ffd22 else 0) else (if j < 336 then (if j = 325 then 0x357a639bff504fddcd6a61fa02ed30f5519 else 0) else (if j = 336 then 0x6b4035c7d82abdc3855031fff46bb159d09 else 0))) else (if j < 371 then (if j < 358 then (if j = 344 then 0x237cd2bfff871013af4b543f347521243ef else 0) else (if j = 358 then 0x80fd6f34ad5b985d7934d75645d904ffcc6 else 0)) else (if j < 384 then (if j = 371 then 0x33bbc3b7ca548deefd5a50fff31d7fe00f8 else 0) else (if j = 384 then 0x723ff6447bd6d65df5b63e185ec513da556 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 390 then (if j = 333 then 0x80001cc93ca613a709fdb49dd775e1689f2 else 0) else (if j = 390 then 0x80001a41a6c120d748e6865f19ba4a6b590 else 0)) else (if j < 394 then (if j = 392 then 0x80376afc016c2427b7616826e69ae22c6b9 else 0) else (if j < 407 then (if j = 394 then 0x800016db138b1ad695b96ba7983e3057a3b else 0) else (if j = 407 then 0x803abf69b2991d68e401f763e429fe425d4 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 211 orth unbiased (211 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 211 orth unbiased (211 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 211 orth unbiased (211 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 211 orth unbiased (211 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 211 orth unbiased (211 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 211 orth unbiased (211 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 211 orth unbiased (211 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 211 orth unbiased (211 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 211 orth unbiased (211 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 211 orth unbiased (211 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 211 orth unbiased (211 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 211 orth unbiased (211 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 5 (fun d => checkPair 211 orth unbiased (211 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 211 pass both released edge tests. -/
theorem checked : Rows 211 212 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row211

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
