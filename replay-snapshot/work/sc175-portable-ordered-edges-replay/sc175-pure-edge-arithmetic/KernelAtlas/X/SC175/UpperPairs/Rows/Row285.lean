import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row285
private def orth (j : Nat) : Nat := (if j < 328 then (if j < 311 then (if j < 307 then (if j = 296 then 0x847ff72b944939328d4853f7e44fd94c515 else 0) else (if j = 307 then 0x8dff950faf46d2b327ff2bf7f3b54379fba else 0)) else (if j < 313 then (if j = 311 then 0x1a3b4e8cbd40dfdf50cbf74b056104ffd19 else 0) else (if j = 313 then 0x933ff83b89273b73b1291dbf251f724dda8 else 0))) else (if j < 349 then (if j < 341 then (if j = 328 then 0x943ff70b813079e4893c1eb7d5d3706219c else 0) else (if j = 341 then 0x3a3b159be83994de88de38b7a56ce7ffd63 else 0)) else (if j < 352 then (if j = 349 then 0x2c3ad59bce3d0eaf8d0c307ff46d44eed26 else 0) else (if j = 352 then 0x75c016b8a3ee918e4d4a32198e990eee534 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 352 then (if j = 296 then 0x8000153d328ce5694aa45fda6a4d9a93662 else 0) else (if j = 352 then 0x80001a4a3584e1e64d7575e127b6506be2a else 0)) else (if j < 391 then (if j = 385 then 0x803ff01ed0960edef2282d943c011ee2660 else 0) else (if j < 405 then (if j = 391 then 0x800016debd2d75f9691e4ca6298a578b188 else 0) else (if j = 405 then 0x8000158d9ea6e0c4c728629d290e6172a37 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 285 orth unbiased (285 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 285 orth unbiased (285 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 285 orth unbiased (285 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 285 orth unbiased (285 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 285 orth unbiased (285 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 285 orth unbiased (285 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 285 orth unbiased (285 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 11 (fun d => checkPair 285 orth unbiased (285 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 285 pass both released edge tests. -/
theorem checked : Rows 285 286 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
end Row285

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
