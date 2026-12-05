import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row098
private def orth (j : Nat) : Nat := (if j < 218 then (if j < 159 then (if j < 131 then (if j < 126 then (if j = 120 then 0x6ec01f010ced93b524fbf3d06e050a4518d else 0) else (if j < 130 then (if j = 126 then 0x8f7ff47dad357c25cb2b471477df7534360 else 0) else (if j = 130 then 0x883ff6c96c283d13c780415115b3be3dfc8 else 0))) else (if j < 134 then (if j < 132 then (if j = 131 then 0x26fa3544f5ffceb4aba636924f114149bd8 else 0) else (if j = 132 then 0x323ff4721bf4084d45235d0d8fa984e84a5 else 0)) else (if j < 139 then (if j = 134 then 0x32f7a535f7ddcd9d29226f0bbffd54c9910 else 0) else (if j = 139 then 0x3abd44295effc885aba64d0bff259136fd9 else 0)))) else (if j < 189 then (if j < 174 then (if j = 159 then 0x82fff47f52385588673c4532b4c1cf38fdf else 0) else (if j < 183 then (if j = 174 then 0x57801f0540e38a467d2ed890dda4e54562d else 0) else (if j = 183 then 0x8efff4bd9c1d7da5d77153ce56afbe2f7a6 else 0))) else (if j < 205 then (if j < 196 then (if j = 189 then 0x35bc138d5cffc9a5cbb75a0f7f415625be5 else 0) else (if j = 196 then 0x183da45945ffca2f2d3a5f422f8554e05ab else 0)) else (if j < 217 then (if j = 205 then 0x86fff3531b3c54f9ef575575333d9e42be1 else 0) else (if j = 217 then 0x937f74ed6e2a3ff4c7803753383bad33b67 else 0))))) else (if j < 284 then (if j < 264 then (if j < 240 then (if j = 218 then 0x7c3f34972422952a2352463961c5645fbff else 0) else (if j < 253 then (if j = 240 then 0x853ff6d98138bb43d33f391725e76a417c2 else 0) else (if j = 253 then 0x3238e4ad37ec4e655bb158521ffd313cf5a else 0))) else (if j < 272 then (if j < 269 then (if j = 264 then 0x1cb7e4d201ed52ce086848170ffd00ff074 else 0) else (if j = 269 then 0x147d954d6cffcf0de4d93bcf6f6138f5535 else 0)) else (if j < 280 then (if j = 272 then 0x767ff6176d0e14c8537738be42fd2c64bbc else 0) else (if j = 280 then 0x22f58501feebcdade4c1530f2ffd2ce64fe else 0)))) else (if j < 314 then (if j < 311 then (if j < 296 then (if j = 284 then 0x6d00df5d16eb147584bfeb4e0ffd0d45552 else 0) else (if j = 296 then 0x927e563d3e1dbff4ef8443541537c02c7f4 else 0)) else (if j < 313 then (if j = 311 then 0x55801fe946ef4985c0fcee4d7d3ce03e249 else 0) else (if j = 313 then 0x87fff481883e7f04535a2ad6195f5d40f3e else 0))) else (if j < 369 then (if j < 328 then (if j = 314 then 0x85fff4db902511088f723abb23dd8c427d8 else 0) else (if j = 328 then 0x877e861d383abff3bb6b225a47b75c3bf9b else 0)) else (if j < 396 then (if j = 369 then 0x417724ed55f3ce95e3404cd3ec598b3bfff else 0) else (if j = 396 then 0x353ad51932edcc1547bf460f5ffd574c36d else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 355 then (if j = 280 then 0x800017f9e98a1f579218931e777269651f3 else 0) else (if j = 355 then 0x803ffc1a0d1f209a69cec0869b77031f638 else 0)) else (if j < 397 then (if j = 379 then 0x800017ce5321a14bea267694a94a8b87de0 else 0) else (if j < 406 then (if j = 397 then 0x803f192ec124d82ffce0d09459adeeb883e else 0) else (if j = 406 then 0x80387836fd8fc01a2e2b765849920baa98a else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 98 orth unbiased (98 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 6 (fun d => checkPair 98 orth unbiased (98 + (304 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 98 pass both released edge tests. -/
theorem checked : Rows 98 99 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 6)] (by decide +kernel)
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
end Row098

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
