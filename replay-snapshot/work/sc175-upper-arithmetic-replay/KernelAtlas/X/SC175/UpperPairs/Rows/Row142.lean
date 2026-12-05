import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row142
private def orth (j : Nat) : Nat := (if j < 398 then (if j = 145 then 0xbe4875d75de81e42f0ee24fa2e14017ea4b else 0) else (if j = 398 then 0xb91d7b022284558ed401b45d9969420df83 else 0))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j = 393 then 0x80001b551182bb94693d6f99a881c9812bb else 0) else (if j < 407 then (if j = 403 then 0x8000178797ae55f215ea5ca0a6e5f8b2e08 else 0) else (if j = 407 then 0x803ff1f7127b5bbebd19c09e2680f4313c6 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 142 orth unbiased (142 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 10 (fun d => checkPair 142 orth unbiased (142 + (256 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 142 pass both released edge tests. -/
theorem checked : Rows 142 143 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window224
  · exact window240
  · exact window256
end Row142

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
