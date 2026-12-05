import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row216
private def orth (j : Nat) : Nat := (if j < 284 then (if j < 264 then (if j < 218 then (if j = 217 then 0x8afff4cd5d3ebab5477b4194b803953e323 else 0) else (if j < 253 then (if j = 218 then 0x7bfd53b3762519988b504bf933191758bff else 0) else (if j = 253 then 0x26b73450e8f014e543a657126ffce14d76a else 0))) else (if j < 272 then (if j < 269 then (if j = 264 then 0x14f3045578e6d89e84ae4ed61e84baffd0a else 0) else (if j = 269 then 0x7a74d4b7f7d6af34fd3e4f9d90cdfe5e4 else 0)) else (if j < 280 then (if j = 272 then 0x75bff4bbcd0e1906db873e7e2430d759bdc else 0) else (if j = 280 then 0x574f3797ffdceefdcc84e0adffccafc163 else 0)))) else (if j < 314 then (if j < 296 then (if j = 284 then 0x8003aea50ed89db584aae510affd254f102 else 0) else (if j < 311 then (if j = 296 then 0x8cfff6712c283bf543894a15f42bc534fd7 else 0) else (if j = 311 then 0x6a801fcd0eea53d52ccef390de20c1479be else 0))) else (if j < 369 then (if j < 328 then (if j = 314 then 0x827f63c3d82055e78f763d7a24955e3a3ff else 0) else (if j = 328 then 0x7efff611234d7b63f3722c1bb7af3148757 else 0)) else (if j < 380 then (if j = 369 then 0x37b564a123f35405a3404c549c11554bfff else 0) else (if j = 380 then 0x4802affd00e2d214fd16dbd04ecc5e5fdfc else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j < 296 then (if j = 280 then 0x8000180e24892116f5e796e68775e66cdc7 else 0) else (if j < 397 then (if j = 296 then 0x80001611b09da338121f97a219798a8bd6a else 0) else (if j = 397 then 0x803ff97e8828dd0facbcc917d9d59fbb45e else 0))) else (if j < 404 then (if j = 403 then 0x803ffc63758dd4147cdc80b227491774222 else 0) else (if j < 406 then (if j = 404 then 0x800017ba2b790f9bce179e22c741a98bdb4 else 0) else (if j = 406 then 0x803a27deca93001a6e5772590a9de99e19f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 216 orth unbiased (216 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 216 orth unbiased (216 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 216 orth unbiased (216 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 216 orth unbiased (216 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 216 orth unbiased (216 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 216 orth unbiased (216 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 216 orth unbiased (216 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 216 orth unbiased (216 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 216 orth unbiased (216 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 216 orth unbiased (216 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 216 orth unbiased (216 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 216 orth unbiased (216 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 216 pass both released edge tests. -/
theorem checked : Rows 216 217 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16)] (by decide +kernel)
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
end Row216

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
