import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row290
private def orth (j : Nat) : Nat := (if j < 304 then (if j = 297 then 0x23b384212be3910ffd2f6c063eacf0cee17 else 0) else (if j < 359 then (if j = 304 then 0x80001e0157dc55c4a134e0521cd0da621c9 else 0) else (if j = 359 then 0x2578f5d4b4eb14effcdf3a0f6d84d5ed238 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 354 then (if j < 330 then (if j = 297 then 0x800016ba878429048a0979abd721bf86dba else 0) else (if j < 353 then (if j = 330 then 0x800019adb39554f8e20684de87f9cea719c else 0) else (if j = 353 then 0x8000185e86a398d8293e7de579b957a016d else 0))) else (if j < 379 then (if j < 359 then (if j = 354 then 0x8000167db3ab1ca77a5976644a256ea3d5d else 0) else (if j = 359 then 0x80001a99d06266b7fd9581279799c7875ba else 0)) else (if j < 406 then (if j = 379 then 0x803ff8663976a5da60df4de74f1090c40f1 else 0) else (if j = 406 then 0x803f1956bb99401cb55d326e7914d0b765e else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 290 orth unbiased (290 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 6 (fun d => checkPair 290 orth unbiased (290 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 290 pass both released edge tests. -/
theorem checked : Rows 290 291 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 6)] (by decide +kernel)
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
end Row290

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
