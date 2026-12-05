import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row300
private def orth (j : Nat) : Nat := (if j < 341 then (if j < 313 then (if j < 311 then (if j = 307 then 0x8b7ff4a7987f94d05bde33fe94092250fe1 else 0) else (if j = 311 then 0x17b0bf70de55186f14a8f012644cdeffd29 else 0)) else (if j < 319 then (if j = 313 then 0x843ff67b64433c53b1403279a36f5f7159e else 0) else (if j = 319 then 0x647ced100168e26437e5ef154415076cf32 else 0))) else (if j < 352 then (if j < 349 then (if j = 341 then 0x2839944bcb52530fd4b540fb1478f8ffd36 else 0) else (if j = 349 then 0x26f604af7a5d4f3ffcf53cbf940577e0d1b else 0)) else (if j < 380 then (if j = 352 then 0x8cc0156926ca539f29553f971ea946d953c else 0) else (if j < 386 then (if j = 380 then 0x23f60f0d195c96cec096dad4356cafffd4a else 0) else (if j = 386 then 0x15f933abe95aceefd4e056fcf25533ffd0e else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 391 then (if j = 380 then 0x80001556c875a2d7e1e87e5ea6e65976a30 else 0) else (if j = 391 then 0x8000175ac5313278cd486761b88e5c899a3 else 0)) else (if j < 404 then (if j = 397 then 0x80001775a775260d20ff9c13674e27aeda4 else 0) else (if j = 404 then 0x800017a998838e3c2683915628dda297224 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 300 orth unbiased (300 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 300 orth unbiased (300 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 300 orth unbiased (300 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 300 orth unbiased (300 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 300 orth unbiased (300 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 300 orth unbiased (300 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 12 (fun d => checkPair 300 orth unbiased (300 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 300 pass both released edge tests. -/
theorem checked : Rows 300 301 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
end Row300

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
