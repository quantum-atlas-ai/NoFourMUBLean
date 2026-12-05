import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row263
private def orth (j : Nat) : Nat := (if j < 336 then (if j < 289 then (if j < 287 then (if j = 266 then 0x9e0013797efb4e8e553b60c7ff5115e617d else 0) else (if j = 287 then 0xf1341e7502ffd394fceafd10bf18f538964 else 0)) else (if j < 333 then (if j = 289 then 0x82fff3ab5c339778ef3a41b554b9ab36ff0 else 0) else (if j = 333 then 0xebee6ea8fbfa59b488b4ffcffea92a3d13b else 0))) else (if j < 384 then (if j < 366 then (if j = 336 then 0xf9b32f9cffffcc74a92af2109e945d4c1fd else 0) else (if j = 366 then 0xcf75759cf3ffd0952b543c538d61594f3e9 else 0)) else (if j < 401 then (if j = 384 then 0xcb790584b2ffd334d7863e93ff78f859b8c else 0) else (if j = 401 then 0xd773a3fcc7ffd355c39552578dd4f03ebe1 else 0))))
private def unbiased (j : Nat) : Nat := (if j = 394 then 0x803ffa9703669d97f4e8b3076c26b433a33 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 263 orth unbiased (263 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 263 orth unbiased (263 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 263 orth unbiased (263 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 263 orth unbiased (263 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 263 orth unbiased (263 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 263 orth unbiased (263 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 263 orth unbiased (263 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 263 orth unbiased (263 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 263 orth unbiased (263 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 1 (fun d => checkPair 263 orth unbiased (263 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 263 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 263 264 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row263

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
