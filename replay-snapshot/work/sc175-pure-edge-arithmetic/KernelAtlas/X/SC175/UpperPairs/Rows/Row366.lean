import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row366
private def orth (j : Nat) : Nat := (if j = 379 then 0x55a6f7bee200565da2603f33e3919e9b2d8 else 0)
private def unbiased (j : Nat) : Nat := (if j < 382 then (if j < 374 then (if j = 373 then 0x803ff53bb72b6819417e7ff0d1070250a6f else 0) else (if j < 375 then (if j = 374 then 0x80001b321374d5f9e576b0a346119a7b200 else 0) else (if j = 375 then 0x800017eda79ce0e58a7997a2d7e58568a55 else 0))) else (if j < 400 then (if j = 382 then 0x8000150d7a9de5e7828e629868364790a59 else 0) else (if j < 404 then (if j = 400 then 0x803ca4021cffdd781509ba905ea1fb3a186 else 0) else (if j = 404 then 0x803ff48aad4021eb0e50bb9fb9cd8a3ee1f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 366 orth unbiased (366 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 366 orth unbiased (366 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 10 (fun d => checkPair 366 orth unbiased (366 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 366 pass both released edge tests. -/
theorem checked : Rows 366 367 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row366

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
