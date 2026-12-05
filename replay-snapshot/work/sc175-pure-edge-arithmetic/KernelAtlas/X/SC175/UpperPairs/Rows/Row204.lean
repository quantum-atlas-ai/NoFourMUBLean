import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row204
private def orth (j : Nat) : Nat := (if j < 288 then (if j < 267 then (if j < 261 then (if j < 236 then (if j = 222 then 0x7c7ff53d70e0d3ff849d4d531f1cd9f1136 else 0) else (if j = 236 then 0x89fffe8126cb9ab600e1d9129de0db6598a else 0)) else (if j < 263 then (if j = 261 then 0x23bd7398f0ead3f507ff4dd3af3111347e1 else 0) else (if j = 263 then 0x257344d4f7d658047fdc46d3effd0d59b34 else 0))) else (if j < 274 then (if j < 273 then (if j = 267 then 0x827dcd290acd26661c8be192effd8e5047e else 0) else (if j = 273 then 0x6f3f4d83ce25a876d001de3607450434182 else 0)) else (if j < 275 then (if j = 274 then 0x607a8df727005e39a50fc8366629193adec else 0) else (if j = 275 then 0x5c00151d0f4fba04df952f5957036240b8a else 0)))) else (if j < 322 then (if j < 292 then (if j < 291 then (if j = 288 then 0x1eb3031fff4bd6f49f7450f49749761a3c4 else 0) else (if j = 291 then 0x1775855cbde696848bc836189dcd0749bff else 0)) else (if j < 312 then (if j = 292 then 0x20703347d73555c703674878e4694c3b3ff else 0) else (if j = 312 then 0x2ffc62e936df52f597ff4c8f0f5d644239b else 0))) else (if j < 381 then (if j < 364 then (if j = 322 then 0x12348253ff31d6a5ffbd4bfc6554eb33bfd else 0) else (if j = 364 then 0x7f3ff4d930e0944fbce55a0e2d48c2e560d else 0)) else (if j < 395 then (if j = 381 then 0x1d79f44911e254743bff31cfffcd3d5aba0 else 0) else (if j = 395 then 0x71c01770b843ba84a78d371b1457ab40fb0 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 381 then (if j < 353 then (if j < 330 then (if j = 322 then 0x8000166dd19565e831d58b62f6f5d6915cc else 0) else (if j = 330 then 0x80001912477855f6929187a7d5e60271625 else 0)) else (if j < 374 then (if j = 353 then 0x80001776797a9b27fe0f6aa89579ec8c252 else 0) else (if j = 374 then 0x80001c060277146a055aa666665d70849e7 else 0))) else (if j < 404 then (if j < 403 then (if j = 381 then 0x80001a7eb1765a773562966bb591a7861c9 else 0) else (if j = 403 then 0x800019031d8d9cd2d1ed84ead6ea02745b3 else 0)) else (if j < 405 then (if j = 404 then 0x803ff37e89385a8de297c56168c9804f1e6 else 0) else (if j = 405 then 0x803ff90518bc59f3c7265c5ff5e2d772279 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 204 orth unbiased (204 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 204 orth unbiased (204 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 204 orth unbiased (204 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 204 orth unbiased (204 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 204 orth unbiased (204 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 204 orth unbiased (204 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 204 orth unbiased (204 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 204 orth unbiased (204 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 204 orth unbiased (204 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 204 orth unbiased (204 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 204 orth unbiased (204 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 204 orth unbiased (204 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 12 (fun d => checkPair 204 orth unbiased (204 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 204 pass both released edge tests. -/
theorem checked : Rows 204 205 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 12)] (by decide +kernel)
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
end Row204

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
