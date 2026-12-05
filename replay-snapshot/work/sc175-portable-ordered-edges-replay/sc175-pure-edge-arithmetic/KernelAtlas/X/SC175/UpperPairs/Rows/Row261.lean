import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row261
private def orth (j : Nat) : Nat := (if j < 325 then (if j < 274 then (if j < 273 then (if j = 266 then 0xb444c5a58dd1ceeffcd6624b8f64f1dad89 else 0) else (if j = 273 then 0x4b4b26f25b4d364d3c013a1276bb0ddddbf else 0)) else (if j < 289 then (if j = 274 then 0x4c04695daa0a78effc48304fe49b6eebdfe else 0) else (if j = 289 then 0x7c3ff3f7e8531165336d45345745be2b36c else 0))) else (if j < 366 then (if j < 348 then (if j = 325 then 0x7bfff45fa24a95556f6e4b7786155f4236f else 0) else (if j = 348 then 0x7abff7dd1c213b441baf4a92d437dd423b6 else 0)) else (if j < 371 then (if j = 366 then 0xca7ed5f0e7f211e337e926d33f211e537ff else 0) else (if j < 384 then (if j = 371 then 0x727ff54be633d2e4bf9d33fbd5294246fcd else 0) else (if j = 384 then 0xba3d7684c9dbd77313ec2b575ffce26ab53 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j = 333 then 0x80001991a5749a18a25c592655c9f795a79 else 0) else (if j = 393 then 0x803e4bce37733ff3643257f1d0dafe7ae65 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 261 orth unbiased (261 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 261 orth unbiased (261 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 261 orth unbiased (261 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 261 orth unbiased (261 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 261 orth unbiased (261 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 261 orth unbiased (261 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 261 orth unbiased (261 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 261 orth unbiased (261 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 261 orth unbiased (261 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 3 (fun d => checkPair 261 orth unbiased (261 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 261 pass both released edge tests. -/
theorem checked : Rows 261 262 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row261

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
