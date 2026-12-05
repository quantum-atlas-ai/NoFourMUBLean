import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row207
private def orth (j : Nat) : Nat := (if j < 296 then (if j < 240 then (if j < 218 then (if j < 217 then (if j = 209 then 0x620016c52534bae51366385ac66f8333b87 else 0) else (if j = 217 then 0x76c01e90bdf815945d50e7587df45f5859f else 0)) else (if j < 221 then (if j = 218 then 0xeeb503391cff4c1ffd596803cfa125d6dbd else 0) else (if j = 221 then 0x147a443bd016d9a6739132bff608ab4f7cd else 0))) else (if j < 256 then (if j < 254 then (if j = 240 then 0x9d831ea4f1eadbb4acd5e8921ffcdb55d0d else 0) else (if j = 254 then 0x8500141539fe10e59f554d50cde16044bd4 else 0)) else (if j < 282 then (if j = 256 then 0xb720343cb1dd6483b7d373ff440fd49ff1 else 0) else (if j = 282 then 0x6a0015e18f2976470f2e60d4167ba92eb3a else 0)))) else (if j < 328 then (if j < 313 then (if j < 308 then (if j = 296 then 0x90401e1869f31d748d4bd75a2fa4606651f else 0) else (if j = 308 then 0xe5b6a478d3ffd30f80ff3bce5da4ddfd5f1 else 0)) else (if j < 314 then (if j = 313 then 0x83c01ed10af595b4a4e8f8128e54dd48166 else 0) else (if j = 314 then 0xeeb5340d37ffcb5f055150491e0d59e95ac else 0))) else (if j < 352 then (if j < 349 then (if j = 328 then 0x96c01e78b3f71e0468d9fed4af411146cbf else 0) else (if j = 349 then 0x15f3347fff161546c78526fda5953140ff1 else 0)) else (if j < 361 then (if j = 352 then 0x954015d8d0f614548b7c3e54bf5d045b375 else 0) else (if j = 361 then 0x6f44b54d1ef6d2f58b2348160c016646fff else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 377 then (if j < 352 then (if j < 349 then (if j = 296 then 0x800014e5d56fa9484e8d716457b20c89dd8 else 0) else (if j = 349 then 0x800018de0f8edc272df2945de9f5d58dd48 else 0)) else (if j < 355 then (if j = 352 then 0x80001a66337de117b53f952607edcc84175 else 0) else (if j = 355 then 0x80001aaa895255cb096698a668715390987 else 0))) else (if j < 403 then (if j < 386 then (if j = 377 then 0x800016cab9a69928ad3e80e64a9d4e9b138 else 0) else (if j = 386 then 0x800017d533baa508b571951baa06028b942 else 0)) else (if j < 405 then (if j = 403 then 0x803ffa17fb5a19611a3c62160c119cb6d9e else 0) else (if j = 405 then 0x803c76b8e5b29f22cfffa492aab298431f4 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 207 orth unbiased (207 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 207 orth unbiased (207 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 207 orth unbiased (207 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 207 orth unbiased (207 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 207 orth unbiased (207 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 207 orth unbiased (207 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 207 orth unbiased (207 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 207 orth unbiased (207 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 207 orth unbiased (207 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 207 orth unbiased (207 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 207 orth unbiased (207 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 207 orth unbiased (207 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 9 (fun d => checkPair 207 orth unbiased (207 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 207 pass both released edge tests. -/
theorem checked : Rows 207 208 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 9)] (by decide +kernel)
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
end Row207

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
