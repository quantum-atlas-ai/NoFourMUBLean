import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row275
private def orth (j : Nat) : Nat := (if j < 325 then (if j < 299 then (if j < 289 then (if j = 287 then 0xa1801f01624ef7c42d1cf253c59f704b8f4 else 0) else (if j = 289 then 0x17712e7d3c5d4b9ffcf9e88ff3d58bf111a else 0)) else (if j < 302 then (if j = 299 then 0xdeace41ad4e0acffcdff991f4f4edf3105 else 0) else (if j < 309 then (if j = 302 then 0x8e801de979ed52e4b0fec34edee9c959d1d else 0) else (if j = 309 then 0x13eee4aa535b001d2fcb6c13f39d6cee306 else 0)))) else (if j < 336 then (if j < 333 then (if j = 325 then 0x1275ae95355b50affcb0ebca04b591e8153 else 0) else (if j = 333 then 0x81823e111059bc043d38ffd444af3e56cf8 else 0)) else (if j < 339 then (if j = 336 then 0xa1c01fbd7d40f6945d11dd4f6573e54613c else 0) else (if j < 384 then (if j = 339 then 0x8c001eb513f695235540d5906e31f763096 else 0) else (if j = 384 then 0xc14503f14e9373a25b98345c4323ff55b4f else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j = 339 then 0x800017b2996cd6a79a797a20e6518996e91 else 0) else (if j = 392 then 0x80001acd3c8018d6bed48fda38d57d8fa2f else 0))

private theorem window0 : allNat 16 (fun d => checkPair 275 orth unbiased (275 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 275 orth unbiased (275 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 275 orth unbiased (275 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 275 orth unbiased (275 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 275 orth unbiased (275 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 275 orth unbiased (275 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 275 orth unbiased (275 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 275 orth unbiased (275 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 5 (fun d => checkPair 275 orth unbiased (275 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 275 pass both released edge tests. -/
theorem checked : Rows 275 276 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 5)] (by decide +kernel)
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
end Row275

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
