import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row251
private def orth (j : Nat) : Nat := (if j < 275 then (if j < 270 then (if j < 268 then (if j = 259 then 0xab024ffd77e20df574c6eec6bd95164d62a else 0) else (if j = 268 then 0x817ff3cef23d5429db6e5af3d26da149ff5 else 0)) else (if j < 271 then (if j = 270 then 0x80bd561d7e317d53e3693d12f51f8d42fff else 0) else (if j = 271 then 0x88bff5cf2a2a1257cfa4487d934d3160381 else 0))) else (if j < 292 then (if j < 288 then (if j = 275 then 0x8fc01e31a3d38fd688e4e10b8d555d445ff else 0) else (if j = 288 then 0xd97725ae7ad7950d5c164859cffcf0f1c8d else 0)) else (if j < 304 then (if j = 292 then 0xbff9658ec2c60d8c74cf6e926ffd4cd4084 else 0) else (if j < 373 then (if j = 304 then 0x813fc2d9b43c3ff457932d0d496f754738c else 0) else (if j = 373 then 0xc47ff35d9bf04b94cfe162891f857234fbf else 0)))))
private def unbiased (_ : Nat) : Nat := 0

private theorem window0 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 251 orth unbiased (251 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 13 (fun d => checkPair 251 orth unbiased (251 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 251 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 251 252 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 13)] (by decide +kernel)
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
end Row251

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
