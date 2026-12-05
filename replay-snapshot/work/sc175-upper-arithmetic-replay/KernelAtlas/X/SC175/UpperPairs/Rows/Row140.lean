import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row140
private def orth (j : Nat) : Nat := (if j < 254 then (if j < 194 then (if j < 183 then (if j < 181 then (if j = 152 then 0x733ffe754a5a4a3e9967dcd4742185f7cdb else 0) else (if j = 181 then 0x76fffd54e36a502e3192cb1374ee27da4d3 else 0)) else (if j < 189 then (if j = 183 then 0xddb6de48fc39fb560d53d5d4236bff4058d else 0) else (if j = 189 then 0x7e3ffe04dee4cd565da2de155e4d93464f4 else 0))) else (if j < 217 then (if j < 196 then (if j = 194 then 0x7d7ffdb175534e6ee134f010268162d88db else 0) else (if j = 196 then 0x7ac20227df43b876dd4c45fca3a3ff4711c else 0)) else (if j < 240 then (if j = 217 then 0xe5f5aec4f62ffff56d41f752b43fdc33d3d else 0) else (if j < 253 then (if j = 240 then 0xd277fd74d04b7f951d67ffd3a37b5054149 else 0) else (if j = 253 then 0x853ffe20d9e187c6460cf7937f28f136d55 else 0))))) else (if j < 296 then (if j < 269 then (if j < 264 then (if j = 254 then 0xfffa0441252cfee587c9820ff38f5131ffd else 0) else (if j = 264 then 0xb402b463ff28fa3589416fb644f3ec0cd83 else 0)) else (if j < 280 then (if j = 269 then 0x8a01f3f39e2ef6e77d5f47f714cbff36d64 else 0) else (if j = 280 then 0xab82d3efff43b8153d287079139fb321190 else 0))) else (if j < 328 then (if j < 313 then (if j = 296 then 0xd7b9bf10b04c7d94c94fe9588343ff3f907 else 0) else (if j = 313 then 0xda33dd6d2635ff45a54bffd114fb444455d else 0)) else (if j < 361 then (if j = 328 then 0xcab46cf8ec4cfe051d7cffd64537114ad14 else 0) else (if j < 396 then (if j = 361 then 0xeab283711158fa561f8558d2654758343ff else 0) else (if j = 396 then 0x8dfe3e990ff30415f9c0ffceeea93140536 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 361 then (if j = 280 then 0x800017c99faad898f5fe792078b9ce895f3 else 0) else (if j < 386 then (if j = 361 then 0x800017c6905897f9125a8367488dd18457b else 0) else (if j = 386 then 0x8000151dbaace6879dfe67e3694e285b642 else 0))) else (if j < 393 then (if j = 392 then 0x803fd9f45fed10c61edd36a46ffe6f40971 else 0) else (if j < 406 then (if j = 393 then 0x803ff893754130e439478f3c781d1067947 else 0) else (if j = 406 then 0x8039b981c2b3801ca9e474abd792c755571 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 140 orth unbiased (140 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 12 (fun d => checkPair 140 orth unbiased (140 + (256 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 140 pass both released edge tests. -/
theorem checked : Rows 140 141 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window208
  · exact window224
  · exact window240
  · exact window256
end Row140

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
