import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row280
private def orth (j : Nat) : Nat := (if j < 347 then (if j < 334 then (if j = 317 then 0xf52e8444a5ffcfbee1994c53ef7ccbfe4ef else 0) else (if j = 334 then 0x157722d3b6541863b7d3463ff2e9536b72f else 0)) else (if j < 363 then (if j = 347 then 0x197743f7bf465742e3ff323f3381276df87 else 0) else (if j = 363 then 0x5b4434df2541d4dfe957557ff53928c3529 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 378 then (if j < 348 then (if j < 347 then (if j = 339 then 0x803ff82da2af1519060462a838094a7aabc else 0) else (if j = 347 then 0x800018b2067e9eb8c1b981da7abdee8699b else 0)) else (if j < 360 then (if j = 348 then 0x803ff9cd4728ebda8e436463f87ef672153 else 0) else (if j = 360 then 0x800018d93688e7189dd9889a9a061d8757b else 0))) else (if j < 401 then (if j < 394 then (if j = 378 then 0x80001a55c89ee216ed4c841c4a9e13715ae else 0) else (if j = 394 then 0x803ff80f328166c4f91cb25ab79d51ae19b else 0)) else (if j < 402 then (if j = 401 then 0x803ff73da17f6634571a565efb49ddb0946 else 0) else (if j = 402 then 0x80001416d28ed4ebe9a562a419722c8d578 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 280 orth unbiased (280 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 280 orth unbiased (280 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 280 orth unbiased (280 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 280 orth unbiased (280 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 280 orth unbiased (280 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 280 orth unbiased (280 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 280 orth unbiased (280 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 280 orth unbiased (280 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 280 pass both released edge tests. -/
theorem checked : Rows 280 281 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16)] (by decide +kernel)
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
end Row280

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
