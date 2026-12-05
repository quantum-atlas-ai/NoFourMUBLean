import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row204

private def orth (j : Nat) : Nat := (if j < 197 then (if j < 105 then (if j < 57 then (if j < 45 then (if j < 22 then (if j = 7 then 0x8f3ffefd10e0a145803bfad13f194b45cd9 else 0) else (if j = 22 then 0x774017a1155234a39b8a3899c487545a3a6 else 0)) else (if j < 46 then (if j = 45 then 0x132ff45bff4759933f6649f65839382938a else 0) else (if j = 46 then 0x7bbc2dc8e2ce2595eca1d693cffd1d5f8d0 else 0))) else (if j < 70 then (if j < 62 then (if j = 57 then 0x1db51524bcda9774abf04b574ffcdc48364 else 0) else (if j = 62 then 0x1db8439cfbebd55473ff3f127f351244beb else 0)) else (if j < 71 then (if j = 70 then 0x176d734fff3f54d5638c4977b7015423fbc else 0) else (if j = 71 then 0x1bf6330bff3cd4065f75457b147d722d3f4 else 0)))) else (if j < 172 then (if j < 141 then (if j < 122 then (if j = 105 then 0x7afff64903d0189e6d074f145c2cefdfe06 else 0) else (if j = 122 then 0x9f0017a8fd2e77e50ba055d5129bf4443ae else 0)) else (if j < 158 then (if j = 141 then 0x797eeddce1c8615630e6c6538ffcc37351f else 0) else (if j = 158 then 0x7d8015d12b4f75f487a43f94565b9653b43 else 0))) else (if j < 184 then (if j < 178 then (if j = 172 then 0x116d04e7ff2457a4f38139bc7540fa4cfd8 else 0) else (if j = 178 then 0x7fbffd28d4d0a35600eddb969ead1f5acf3 else 0)) else (if j < 193 then (if j = 184 then 0x83fff57148ce545f35116b8f8d9cdad49c7 else 0) else (if j < 195 then (if j = 193 then 0xfb5d568abe31ac313ff31d70fd0bc6338e else 0) else (if j = 195 then 0x5d7b6edfa8005d58a0a4de7995e4e934dba else 0)))))) else (if j < 275 then (if j < 263 then (if j < 236 then (if j < 222 then (if j = 197 then 0x7a7fa58582d9510f6ccd620eaffce3d1d64 else 0) else (if j = 222 then 0x7c7ff53d70e0d3ff849d4d531f1cd9f1136 else 0)) else (if j < 261 then (if j = 236 then 0x89fffe8126cb9ab600e1d9129de0db6598a else 0) else (if j = 261 then 0x23bd7398f0ead3f507ff4dd3af3111347e1 else 0))) else (if j < 273 then (if j < 267 then (if j = 263 then 0x257344d4f7d658047fdc46d3effd0d59b34 else 0) else (if j = 267 then 0x827dcd290acd26661c8be192effd8e5047e else 0)) else (if j < 274 then (if j = 273 then 0x6f3f4d83ce25a876d001de3607450434182 else 0) else (if j = 274 then 0x607a8df727005e39a50fc8366629193adec else 0)))) else (if j < 312 then (if j < 291 then (if j < 288 then (if j = 275 then 0x5c00151d0f4fba04df952f5957036240b8a else 0) else (if j = 288 then 0x1eb3031fff4bd6f49f7450f49749761a3c4 else 0)) else (if j < 292 then (if j = 291 then 0x1775855cbde696848bc836189dcd0749bff else 0) else (if j = 292 then 0x20703347d73555c703674878e4694c3b3ff else 0))) else (if j < 364 then (if j < 322 then (if j = 312 then 0x2ffc62e936df52f597ff4c8f0f5d644239b else 0) else (if j = 322 then 0x12348253ff31d6a5ffbd4bfc6554eb33bfd else 0)) else (if j < 381 then (if j = 364 then 0x7f3ff4d930e0944fbce55a0e2d48c2e560d else 0) else (if j < 395 then (if j = 381 then 0x1d79f44911e254743bff31cfffcd3d5aba0 else 0) else (if j = 395 then 0x71c01770b843ba84a78d371b1457ab40fb0 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 381 then (if j < 353 then (if j < 330 then (if j = 322 then 0x8000166dd19565e831d58b62f6f5d6915cc else 0) else (if j = 330 then 0x80001912477855f6929187a7d5e60271625 else 0)) else (if j < 374 then (if j = 353 then 0x80001776797a9b27fe0f6aa89579ec8c252 else 0) else (if j = 374 then 0x80001c060277146a055aa666665d70849e7 else 0))) else (if j < 404 then (if j < 403 then (if j = 381 then 0x80001a7eb1765a773562966bb591a7861c9 else 0) else (if j = 403 then 0x800019031d8d9cd2d1ed84ead6ea02745b3 else 0)) else (if j < 405 then (if j = 404 then 0x803ff37e89385a8de297c56168c9804f1e6 else 0) else (if j = 405 then 0x803ff90518bc59f3c7265c5ff5e2d772279 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 204 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 204 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 204 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 204 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 204 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 204 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 204 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 204 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 204 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 204 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 204 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 204 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 204 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 204 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 204 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 204 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 204 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 204 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 204 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 204 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 204 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 204 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 204 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 204 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 204 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 204 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 204. -/
theorem checked : Rows 204 205 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row204

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
