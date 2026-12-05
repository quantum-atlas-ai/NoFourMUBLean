import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row228
private def orth (j : Nat) : Nat := (if j = 245 then 0xc870861ba9d3993414eb007b0f650189d4e else 0)
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j < 342 then (if j = 298 then 0x8000168eb8b56355314f431bf872a9b19aa else 0) else (if j < 389 then (if j = 342 then 0x80001461f9cbe927bd3e3f5938969eb69d4 else 0) else (if j = 389 then 0x803ffa36e60dca8c66953072075da2e610e else 0))) else (if j < 401 then (if j = 398 then 0x8031da12d274dedba401b651556dad926c1 else 0) else (if j < 403 then (if j = 401 then 0x8000150c92a02879fea5515708f6669aa3d else 0) else (if j = 403 then 0x80009b2bff72981071d0656085c20cb9603 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 228 orth unbiased (228 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 228 orth unbiased (228 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 228 orth unbiased (228 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 228 orth unbiased (228 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 228 orth unbiased (228 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 228 orth unbiased (228 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 228 orth unbiased (228 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 228 orth unbiased (228 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 228 orth unbiased (228 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 228 orth unbiased (228 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 228 orth unbiased (228 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 4 (fun d => checkPair 228 orth unbiased (228 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 228 pass both released edge tests. -/
theorem checked : Rows 228 229 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row228

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
