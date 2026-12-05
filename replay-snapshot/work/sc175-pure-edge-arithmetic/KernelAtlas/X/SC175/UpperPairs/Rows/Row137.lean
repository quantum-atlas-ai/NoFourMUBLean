import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row137
private def orth (j : Nat) : Nat := (if j < 264 then (if j < 209 then (if j < 183 then (if j < 156 then (if j = 139 then 0x66811383c250d323abff3bfde281626c780 else 0) else (if j < 161 then (if j = 156 then 0x5f556a3f324bc5458f811bff5136a571b1 else 0) else (if j = 161 then 0x1339c4afff463a72857638fe63abc06c0dd else 0))) else (if j < 189 then (if j = 183 then 0xf4362e10ff4e1e4ebcb2d3d4a69887ffd3c else 0) else (if j < 196 then (if j = 189 then 0x6d4012cfc261146413be4cfac33d395e3a2 else 0) else (if j = 196 then 0x704155877e35d72f5d013dfff5a8dfd0980 else 0)))) else (if j < 240 then (if j < 215 then (if j = 209 then 0x57906ffff2338847d0e297b55dfad47566 else 0) else (if j < 217 then (if j = 215 then 0x8340164ceee895edd50a44606e10ded7529 else 0) else (if j = 217 then 0xfff25f7cbb33200f68bff852662c7ffecf4 else 0))) else (if j < 248 then (if j = 240 then 0xf0374dd8944e9d4f3d1affd2e3c53dea4fd else 0) else (if j < 253 then (if j = 248 then 0x9a0014a0faf70baea59f5f5a1dc50af5891 else 0) else (if j = 253 then 0x83001393993f17d503cb51f642796486739 else 0))))) else (if j < 313 then (if j < 280 then (if j < 269 then (if j = 264 then 0x938294afcf3ed7ad952b52737640dcffd15 else 0) else (if j < 278 then (if j = 269 then 0x798015bfb931590e4cf1383856e8ccf0553 else 0) else (if j = 278 then 0x8ec0e50515ffd12e211268225d04d6e508f else 0))) else (if j < 282 then (if j = 280 then 0x91c014cbe24d925e84f04ff95460fefa52c else 0) else (if j < 307 then (if j = 282 then 0xbef782f9e37f723592f467ff4bf8b2b980 else 0) else (if j = 307 then 0x8700153121ecd0fdd55b5d9dbde514d30d7 else 0)))) else (if j < 369 then (if j < 328 then (if j = 313 then 0xf86eee908340a2dea102ffcbd51d32f88e8 else 0) else (if j < 335 then (if j = 328 then 0xe8b06ea4544a5d6e8563ffd2f49d4ce60c7 else 0) else (if j = 335 then 0xf397517ff3c3e6391021d3c43a3cd6c961 else 0))) else (if j < 377 then (if j = 369 then 0x6800144bd250151287ea34fbe468fb5b3ee else 0) else (if j < 387 then (if j = 377 then 0x12b1f653c54079f30d443a7ff3df8b50156 else 0) else (if j = 387 then 0x19b7460fca4ff7e2dd4053b813dfff4e502 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 396 then (if j = 355 then 0x80001915f45e594b09f98159d9418698627 else 0) else (if j = 396 then 0x80001acdb6b99a4868f4815cfa91e7709df else 0))

private theorem window0 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 137 orth unbiased (137 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 15 (fun d => checkPair 137 orth unbiased (137 + (256 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 137 pass both released edge tests. -/
theorem checked : Rows 137 138 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row137

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
