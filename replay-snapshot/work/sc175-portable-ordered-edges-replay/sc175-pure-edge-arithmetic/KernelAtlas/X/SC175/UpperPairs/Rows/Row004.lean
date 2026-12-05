import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row004
private def orth (j : Nat) : Nat := (if j < 177 then (if j < 99 then (if j < 59 then (if j < 35 then (if j < 31 then (if j = 16 then 0x5fc01595d3e4902de4ba4ad0ef28eee9d68 else 0) else (if j = 31 then 0x9c81f26f8e42530767c550790489562e3ff else 0)) else (if j < 43 then (if j = 35 then 0x900013ed54e450d487f247cf2ea955487cf else 0) else (if j = 43 then 0x764016113de5548ed8ac47cf4e18c3e1a1e else 0))) else (if j < 77 then (if j < 75 then (if j = 59 then 0x1a325e5970e4dcf5f819ffcb0f3d8f3212c else 0) else (if j = 75 then 0x183fffd523f65235e474fb4a7edcc23a20b else 0)) else (if j < 78 then (if j = 77 then 0xf773d638e84afb62cbf7151a056f804cbff else 0) else (if j < 97 then (if j = 78 then 0x960013a7db398f85efe33b3c75a95d263ed else 0) else (if j = 97 then 0xe5f894194033fa5537f9454e1697ff36b8c else 0))))) else (if j < 136 then (if j < 117 then (if j < 109 then (if j = 99 then 0x928014afaf29166517d8373d5584dd497ec else 0) else (if j = 109 then 0x728014e971e2119ee4fa628b1d9ceadc603 else 0)) else (if j < 124 then (if j = 117 then 0x676cdb0cbeb2345349cfc4f0ffd25434ee else 0) else (if j = 124 then 0x1774ce8cede41b85b4bcd68e8ffca45e5a1 else 0))) else (if j < 149 then (if j < 144 then (if j = 136 then 0x8c401377a94b12c56bc64cf726757920bc3 else 0) else (if j = 144 then 0x71c014bfaf43d503d3d0443bc8090b34356 else 0)) else (if j < 155 then (if j = 149 then 0x830015051cdb15b3abf13d529f750660f7d else 0) else (if j < 162 then (if j = 155 then 0xeeb385391f3f7ac3b3ff295226afbd43fc2 else 0) else (if j = 162 then 0x8d401357713f951647da4ebb65350442bb6 else 0)))))) else (if j < 279 then (if j < 208 then (if j < 191 then (if j < 190 then (if j = 177 then 0xf47266b51749b6f2a3ff3352f4dfbd587af else 0) else (if j = 190 then 0x6d40162571d6d70db0cf4ad44d64d6e69c8 else 0)) else (if j < 200 then (if j = 191 then 0xdb39c339145e3c7383ff095659cb595874b else 0) else (if j = 200 then 0x116e2d3cbedb24c590d6dbd1cffcf25d110 else 0))) else (if j < 230 then (if j < 210 then (if j = 208 then 0x65001377db5793231bf2533529ed5008776 else 0) else (if j = 210 then 0x7d40547cefed1573ffe83fd62e4cf545fff else 0)) else (if j < 247 then (if j = 230 then 0x674274e0f3d994d493ff4b944ffcf24df66 else 0) else (if j < 258 then (if j = 247 then 0x1136bfd52ceb1a84b85dfa47effcd455970 else 0) else (if j = 258 then 0x192cfd9126dda155d475eb4dcffd6b450f9 else 0))))) else (if j < 337 then (if j < 290 then (if j < 289 then (if j = 279 then 0xf0ec67813f3cf5c367b93f5493ff934a7ff else 0) else (if j = 289 then 0x52022571e3e892fe984a3bd53ffcb4fdd15 else 0)) else (if j < 299 then (if j = 290 then 0x71c1140d44d9501553ff57d01f9d463ef77 else 0) else (if j < 325 then (if j = 299 then 0x6a8135957be3987e54763b178da8acffd87 else 0) else (if j = 325 then 0x5541551da7e6120f288f570deffca7e7584 else 0)))) else (if j < 358 then (if j < 344 then (if j = 337 then 0xeb2fd66d242bf8551bc7571163ffff37bb1 else 0) else (if j = 344 then 0x7440136131e9d394efdc56d2fe652439bd4 else 0)) else (if j < 390 then (if j = 358 then 0xdbfc822d484efd148bff1ad189ef893cb88 else 0) else (if j < 393 then (if j = 390 then 0x70c4148559d414f40be553d07ffd165c725 else 0) else (if j = 393 then 0x76c0148d20e416d3abd43fd67f14cf5e78d else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 394 then (if j < 348 then (if j = 162 then 0x80001701f7a12607259d8bdbd85216811e6 else 0) else (if j = 348 then 0x800016163f322c29725763a3d63a4389640 else 0)) else (if j < 398 then (if j = 394 then 0x80001996bf8694d9212f93e437859c869d7 else 0) else (if j = 398 then 0x803dfae5f49d9eebb8016457a6b6d8606ef else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 4 orth unbiased (4 + (384 + d))) = true :=
  by decide +kernel

private theorem window400 : allNat 4 (fun d => checkPair 4 orth unbiased (4 + (400 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 4 pass both released edge tests. -/
theorem checked : Rows 4 5 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window272
  · exact window288
  · exact window304
  · exact window320
  · exact window336
  · exact window352
  · exact window368
  · exact window384
  · exact window400
end Row004

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
