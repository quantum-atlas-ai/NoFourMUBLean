import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row255
private def orth (j : Nat) : Nat := (if j < 307 then (if j < 278 then (if j = 272 then 0x7abff403ae45ffc4c50e53ff43cbd23cd06 else 0) else (if j < 282 then (if j = 278 then 0x7b7ff4490e4fbf2403b15f9102cfe0423d8 else 0) else (if j = 282 then 0x2af4dcc151487ff4e924f29195036e42566 else 0))) else (if j < 335 then (if j = 307 then 0x84feb4c11063bff37358528f93e38e57bda else 0) else (if j < 387 then (if j = 335 then 0x38f4cc21394efff47169f85383cb455e936 else 0) else (if j = 387 then 0x3539ddd9054cfff4194ef7d4936fa74cd24 else 0))))
private def unbiased (j : Nat) : Nat := (if j = 361 then 0x8000162a4e5764f8ae5254e535866d9024b else 0)

private theorem window0 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 255 orth unbiased (255 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 9 (fun d => checkPair 255 orth unbiased (255 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 255 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 255 256 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 9)] (by decide +kernel)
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
end Row255

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
