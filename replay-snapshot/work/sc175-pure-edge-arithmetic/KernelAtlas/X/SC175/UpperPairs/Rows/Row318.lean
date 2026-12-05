import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row318
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 404 then (if j < 402 then (if j = 357 then 0x800014863da028d8a96a7caecab1f259d1d else 0) else (if j = 402 then 0x803ff39faa63825fe5c34db4f585a0cd545 else 0)) else (if j < 407 then (if j = 404 then 0x800017aad883d0ba917f92a409deb550509 else 0) else (if j = 407 then 0x80001922db941bdafc1185e229ad8e71a08 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 318 orth unbiased (318 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 318 orth unbiased (318 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 318 orth unbiased (318 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 318 orth unbiased (318 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 318 orth unbiased (318 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 10 (fun d => checkPair 318 orth unbiased (318 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 318 pass both released edge tests. -/
theorem checked : Rows 318 319 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row318

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
