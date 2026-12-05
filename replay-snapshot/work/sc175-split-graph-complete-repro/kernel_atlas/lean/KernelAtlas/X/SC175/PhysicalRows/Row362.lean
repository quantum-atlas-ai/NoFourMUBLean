import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row362

private def orth (j : Nat) : Nat := (if j < 181 then (if j < 120 then (if j < 79 then (if j < 23 then (if j = 18 then 0xb8c47d81aa6cc6cecd25ffd104f5a4d90ac else 0) else (if j = 23 then 0x8ac42cbd5744bff3cd75f2d2e463645ad20 else 0)) else (if j < 86 then (if j = 79 then 0xeefc4a4fe563ff3b79460543203f347bac else 0) else (if j < 103 then (if j = 86 then 0x8b823d8d17483ff4315cf35493c3b049d22 else 0) else (if j = 103 then 0x844013f3b545bfe41936647d63a3e7378ed else 0)))) else (if j < 139 then (if j < 131 then (if j = 120 then 0xa146ec4936497ff4597ef9d494e73853d10 else 0) else (if j < 135 then (if j = 131 then 0x8ad64dcdd717ff303684596126fd857fb7 else 0) else (if j = 135 then 0xe1f99e8d4eefc25611a7ea89cffd9d3c12e else 0))) else (if j < 159 then (if j = 139 then 0x23f375bd1b46fff42354709332c3555bf98 else 0) else (if j < 174 then (if j = 159 then 0xb440be056e72001f0587fe9712f9a1f5062 else 0) else (if j = 174 then 0x9a039cad3b45fff4b159f013852b6945d3d else 0))))) else (if j < 284 then (if j < 221 then (if j < 189 then (if j = 181 then 0xa6c225dbb6403ff26d398af914ff8f15521 else 0) else (if j < 194 then (if j = 189 then 0x21b25600ea417ff403928095715b6c4f3a9 else 0) else (if j = 194 then 0x840175079729fff585215fb9459bd124127 else 0))) else (if j < 253 then (if j = 221 then 0x7e40d477dc3a7f54c4f867bb83cfff1cd46 else 0) else (if j < 256 then (if j = 253 then 0x1b704610c74dfff367a776598063a957b6f else 0) else (if j = 256 then 0x99022527bb40fff3e9007a7cc4179f1d133 else 0)))) else (if j < 349 then (if j < 311 then (if j = 284 then 0x9a875b6532563ff4857df4d6b477046211a else 0) else (if j < 341 then (if j = 311 then 0x96c66c1561453ff4ed4cf791a56f2c4bd52 else 0) else (if j = 341 then 0x8301352fd42cfff558d86bf8a52bcf0bd7e else 0))) else (if j < 369 then (if j = 349 then 0x8cc174d7823efff4f51265fca4db7c3391f else 0) else (if j < 380 then (if j = 369 then 0x15afa43cfa5afff48f69585114237c447f9 else 0) else (if j = 380 then 0x7f419d6d543fbff4613ceed0b4cb8e4795d else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 373 then (if j < 307 then (if j < 253 then (if j = 189 then 0x8000163e3d9a581a11c75ba6186a8e7a1a2 else 0) else (if j < 297 then (if j = 253 then 0x80001815eea69ae9c5556025186e7f7a5ad else 0) else (if j = 297 then 0x803ff979f57d5739e1ce587044c34166590 else 0))) else (if j < 314 then (if j < 308 then (if j = 307 then 0x800016be575da6d7224e4ee804c6d985626 else 0) else (if j = 308 then 0x800017459887ac6839a454dfb7f2ca62662 else 0)) else (if j < 330 then (if j = 314 then 0x800016b25f7fe1c606585566877e9c6363d else 0) else (if j = 330 then 0x803ff6b6718a9e76e6188a1b33c6a6b31c3 else 0)))) else (if j < 391 then (if j < 379 then (if j = 373 then 0x803ff5226e57a2195e758a5adb9a794b59e else 0) else (if j < 389 then (if j = 379 then 0x80001a8a7f506707655584e4b8ea455b5b7 else 0) else (if j = 389 then 0x803ff6d17e85b904eded3eeeb21bd09b558 else 0))) else (if j < 400 then (if j < 392 then (if j = 391 then 0x80001ad97b31b077e609939574fe6e96654 else 0) else (if j = 392 then 0x803928098f72566507ff755706d1bb6c79a else 0)) else (if j < 403 then (if j = 400 then 0x800018a5a05ae9d975d29056f5c25791e42 else 0) else (if j = 403 then 0x803ff64710971d73a2439cd7448248c05b0 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 362 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 362 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 362 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 362 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 362 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 362 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 362 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 362 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 362 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 362 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 362 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 362 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 362 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 362 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 362 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 362 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 362 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 362 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 362 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 362 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 362 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 362 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 362 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 362 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 362 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 362 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 362. -/
theorem checked : Rows 362 363 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row362

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
