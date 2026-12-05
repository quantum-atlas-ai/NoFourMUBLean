import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row192
private def orth (j : Nat) : Nat := (if j = 406 then 0x5ba5374908c6c01e6672709093c31bc3a1c else 0)
private def unbiased (j : Nat) : Nat := (if j < 404 then (if j < 402 then (if j = 331 then 0x803ff4470a69569f94f27277d3c158bfd74 else 0) else (if j = 402 then 0x803ff1dfb27b882fa57e6ff423a56bcc17b else 0)) else (if j < 407 then (if j = 404 then 0x800017fe72720dfbc1f88d5ce816b672977 else 0) else (if j = 407 then 0x800018eea19bdebb000a835ea935be72634 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 192 orth unbiased (192 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 8 (fun d => checkPair 192 orth unbiased (192 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 192 pass both released edge tests. -/
theorem checked : Rows 192 193 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row192

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
