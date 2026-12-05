import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row344
private def orth (j : Nat) : Nat := (if j < 359 then (if j = 354 then 0xacc5f8615137b7637367401753cb624e3ff else 0) else (if j = 359 then 0x1af8969d40e8521ffc5827929f20c9f55d4 else 0))
private def unbiased (j : Nat) : Nat := (if j < 389 then (if j < 373 then (if j < 364 then (if j = 355 then 0x803ff8661828a268e6ce8e5e1a95976b9fb else 0) else (if j = 364 then 0x800018c58d85e4fa793f6a1c96363caee0b else 0)) else (if j < 374 then (if j = 373 then 0x803ffaa2a27cd2de0813939ab769adeb0d4 else 0) else (if j < 386 then (if j = 374 then 0x803ffd9c9296e205024b9010c7f28a4c2fe else 0) else (if j = 386 then 0x803ff74e587cdee7ca033bdd17d5edcca2c else 0)))) else (if j < 400 then (if j < 391 then (if j = 389 then 0x80001815347e1e8816e25f98a8da4898a17 else 0) else (if j < 398 then (if j = 391 then 0x803ff97e052c27644f6329ac53298f8fffd else 0) else (if j = 398 then 0x803e985df063d77ffcf33edd54aa1eee62f else 0))) else (if j < 402 then (if j = 400 then 0x803d16be005edab74b5a302c72f5818efff else 0) else (if j < 406 then (if j = 402 then 0x803ff22674788bbb43968cd5b4c6ad3d79f else 0) else (if j = 406 then 0x803ff9327b83895c5d8010eca76170b2ee0 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 344 orth unbiased (344 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 344 orth unbiased (344 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 344 orth unbiased (344 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 344 orth unbiased (344 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 344 pass both released edge tests. -/
theorem checked : Rows 344 345 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row344

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
