import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row256
private def orth (j : Nat) : Nat := (if j < 347 then (if j < 334 then (if j < 300 then (if j = 285 then 0xdcf89467ff34913ef5464d7d641cd6fa130 else 0) else (if j < 320 then (if j = 300 then 0xdf33952fff28951dfd433b37864cf1ffd1a else 0) else (if j = 320 then 0xd67b445bff3ccf5ec153487cf45d3cf54e8 else 0))) else (if j < 343 then (if j = 334 then 0x86fe05dc95e7920dadcb46544e94d8ffd27 else 0) else (if j < 346 then (if j = 343 then 0x95c0e72fba2ef8c3f537253ff4c77753179 else 0) else (if j = 346 then 0xab00151fda36fb44354117fce4778375d5b else 0)))) else (if j < 362 then (if j < 356 then (if j = 347 then 0x83bff630c5e08efda5d44c96de0d05f78fc else 0) else (if j < 360 then (if j = 356 then 0xea779393e459d3e3fb953cfff349395bb94 else 0) else (if j = 360 then 0x89fff624b3ff513e5d1d51a39dc4d4e809b else 0))) else (if j < 376 then (if j = 362 then 0x670227a7cc4179f1d133527bb40fff3e900 else 0) else (if j < 399 then (if j = 376 then 0xde725543ff3d94fdccf94c760500d1ff560 else 0) else (if j = 399 then 0xea37750bff29116f712932ffa5150af491a else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 378 then (if j = 360 then 0x80001855a156ea96b29b72a1979a226e65b else 0) else (if j = 378 then 0x80001a62aa7221a4e9a37f27c6d2565fe00 else 0)) else (if j < 393 then (if j = 391 then 0x800018f2c3106ae931c58e6486459184e4a else 0) else (if j = 393 then 0x803ffc5cdd90b2d690f9643086813a75eb8 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 256 orth unbiased (256 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 256 orth unbiased (256 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 256 orth unbiased (256 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 256 orth unbiased (256 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 256 orth unbiased (256 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 256 orth unbiased (256 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 256 orth unbiased (256 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 256 orth unbiased (256 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 256 orth unbiased (256 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 8 (fun d => checkPair 256 orth unbiased (256 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 256 pass both released edge tests. -/
theorem checked : Rows 256 257 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 8)] (by decide +kernel)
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
end Row256

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
