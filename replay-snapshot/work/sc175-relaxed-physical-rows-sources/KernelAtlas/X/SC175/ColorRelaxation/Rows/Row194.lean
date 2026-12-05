import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row194
private def orth (j : Nat) : Nat := (if j < 320 then (if j < 242 then (if j < 207 then (if j = 198 then 0x8a7ff5ccfad1d7de19494ada4e452dcbd45 else 0) else (if j < 227 then (if j = 207 then 0xdc3773278d8810c36ba448bff1e5a95037d else 0) else (if j = 227 then 0x837fff54ef734e5da91fd75f644ce3e9d0f else 0))) else (if j < 285 then (if j = 242 then 0x86feffd4e15999de1ca0de14d5b0aeffd22 else 0) else (if j < 300 then (if j = 285 then 0xd3ff0203fb5d8eefc13157bf31c94affcf4 else 0) else (if j = 300 then 0xd33853bbc154139ead1d487674c562ffce7 else 0)))) else (if j < 356 then (if j < 334 then (if j = 320 then 0xc5fff20fbb708def614952bdb28dc8efcb1 else 0) else (if j < 343 then (if j = 334 then 0x823ff514d8c7123d7e4567490d614ff754f else 0) else (if j = 343 then 0xab40753785463ff3bd28307c8283867118d else 0))) else (if j < 376 then (if j < 362 then (if j = 356 then 0xc679c33f52a694e3a30e523ff461882df61 else 0) else (if j = 362 then 0x7c0175fb9459bd1241275079729fff58521 else 0)) else (if j < 399 then (if j = 376 then 0xd636541be75ad27dfd0151b613d520ffd46 else 0) else (if j = 399 then 0xdc7bc39fba580f4fd51739bff3f174efceb else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j = 365 then 0x8000181186386cc9de51a198161e679f18f else 0) else (if j < 399 then (if j = 393 then 0x803ffbd4fd9bb265d10677a8d4d9737eaf2 else 0) else (if j = 399 then 0x80001a99ef6022f56264a31a46422a7224f else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 194 orth unbiased (194 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 6 (fun d => checkPair 194 orth unbiased (194 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 194 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 194 195 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row194

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
