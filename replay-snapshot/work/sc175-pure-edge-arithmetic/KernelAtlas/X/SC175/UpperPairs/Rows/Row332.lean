import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row332
private def orth (j : Nat) : Nat := (if j = 403 then 0x71d145e3e4cdcdf0068d8af4fa8d7b291c3 else 0)
private def unbiased (j : Nat) : Nat := (if j < 380 then (if j < 350 then (if j = 340 then 0x803ff6871e35d27ef98543f62791b3ab14c else 0) else (if j < 372 then (if j = 350 then 0x803ff14cc0c2a3d9734985da6e592212f41 else 0) else (if j = 372 then 0x800015655e7aa7f96a8653d49a925578a8e else 0))) else (if j < 396 then (if j < 394 then (if j = 380 then 0x80001746076a21a94a149ed937ee715da10 else 0) else (if j = 394 then 0x803ff55f1931f519dd025c989bb3e531d6b else 0)) else (if j < 406 then (if j = 396 then 0x800019e6629d9145a2329460da715a47a8e else 0) else (if j = 406 then 0x803ab66153bcc01e668a5596083ad5d5912 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 332 orth unbiased (332 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 332 orth unbiased (332 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 332 orth unbiased (332 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 332 orth unbiased (332 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 12 (fun d => checkPair 332 orth unbiased (332 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 332 pass both released edge tests. -/
theorem checked : Rows 332 333 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row332

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
