import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row205
private def orth (j : Nat) : Nat := (if j < 246 then (if j < 232 then (if j < 216 then (if j = 207 then 0x932e58cb0fd4d1fad3c31d43ff4f7ffd02 else 0) else (if j < 219 then (if j = 216 then 0x7cbe5553543fd673cfff26f6f3719c8bf4f else 0) else (if j = 219 then 0x8abff7035d5038933d4b36b6c4238b6698c else 0))) else (if j < 241 then (if j = 232 then 0x26b4160b6044133f94f538fff4611ad499a else 0) else (if j < 244 then (if j = 241 then 0x7e7ff8637b3d38e2dd332f3c84678a5358c else 0) else (if j = 244 then 0x123595bb942f56cffcd620fe261502ee95a else 0)))) else (if j < 293 then (if j < 257 then (if j = 246 then 0x8ffff82f5f587562414f59f6d423c847d3c else 0) else (if j < 262 then (if j = 257 then 0x73fff53f9343d7927bf72b3794350f83bb1 else 0) else (if j = 262 then 0x24b5f5a3b64654ee44ea3833c5f11affd4f else 0))) else (if j < 346 then (if j < 343 then (if j = 293 then 0x2139b4cfb03fd14ffd0b2fbe44f153f3502 else 0) else (if j = 343 then 0x91401cf1034edf0ed4e1e2cd655d26f115f else 0)) else (if j < 356 then (if j = 346 then 0x91001cc50056187eed34ed14b42d47da147 else 0) else (if j = 356 then 0x18edd5e4daf48ffe51494d56fdc4fdffcee else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 365 then (if j = 255 then 0x800014a1a364e7aafa6a5f177a3982a8a5b else 0) else (if j < 372 then (if j = 365 then 0x80001821d525ef165b067858f7d9fc77ebf else 0) else (if j = 372 then 0x800018ad4d51a9f99e3d8657c8c234961b0 else 0))) else (if j < 393 then (if j = 379 then 0x8000185b5000e22e4ce2592319661d885d3 else 0) else (if j < 401 then (if j = 393 then 0x803ffb0daa43fab24a4836dc4bedb2b89d3 else 0) else (if j = 401 then 0x803838b801bea368d26d752bc6714480291 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 205 orth unbiased (205 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 205 orth unbiased (205 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 205 orth unbiased (205 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 205 orth unbiased (205 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 205 orth unbiased (205 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 205 orth unbiased (205 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 205 orth unbiased (205 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 205 orth unbiased (205 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 205 orth unbiased (205 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 205 orth unbiased (205 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 205 orth unbiased (205 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 205 orth unbiased (205 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 11 (fun d => checkPair 205 orth unbiased (205 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 205 pass both released edge tests. -/
theorem checked : Rows 205 206 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row205

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
