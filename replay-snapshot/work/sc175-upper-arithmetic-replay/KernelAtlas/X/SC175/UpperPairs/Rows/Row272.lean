import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row272
private def orth (j : Nat) : Nat := (if j < 343 then (if j < 317 then (if j = 293 then 0x39b7d3dfff4c126c619c56b544cd6af04f4 else 0) else (if j = 317 then 0x8d3ff2c3d3634fb553a1633d51118b5936c else 0)) else (if j < 372 then (if j = 343 then 0x8a801e3c546ae01cb544eb91046167fc4d3 else 0) else (if j = 372 then 0x83bff487d940d3351f895375a3e912637c1 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 372 then (if j < 327 then (if j = 317 then 0x80001899ebb35e5954e67ea199c2335d9d4 else 0) else (if j < 365 then (if j = 327 then 0x80001bae9e6ea3e335b3972a65827b4dded else 0) else (if j = 365 then 0x800018e65224ed258eae89e6162e674da50 else 0))) else (if j < 379 then (if j = 372 then 0x800019953e57aab846438f2138225f6a1a2 else 0) else (if j < 401 then (if j = 379 then 0x800017c36300a2fded006463b8ee367b1d7 else 0) else (if j = 401 then 0x803717d801c423f93a6d74aea63db85ae93 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 272 orth unbiased (272 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 272 orth unbiased (272 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 272 orth unbiased (272 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 272 orth unbiased (272 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 272 orth unbiased (272 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 272 orth unbiased (272 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 272 orth unbiased (272 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 272 orth unbiased (272 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 8 (fun d => checkPair 272 orth unbiased (272 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 272 pass both released edge tests. -/
theorem checked : Rows 272 273 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
end Row272

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
