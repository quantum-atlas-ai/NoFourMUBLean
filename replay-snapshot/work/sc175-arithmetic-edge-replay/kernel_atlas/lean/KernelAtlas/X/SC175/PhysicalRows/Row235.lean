import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row235

private def orth (j : Nat) : Nat := (if j < 211 then (if j < 105 then (if j < 57 then (if j < 45 then (if j < 22 then (if j = 7 then 0x93bf5ffd50e6d196087bf5cbddf12a3a5dd else 0) else (if j = 22 then 0x5201a50d553bbff337ae299366bb8b3d3f7 else 0)) else (if j < 46 then (if j = 45 then 0x13bf84177a3ad1e5e7ff493cf531302ffd3 else 0) else (if j = 46 then 0x80fedffcf7e21775bc9ce00d7fd0dd4e59f else 0))) else (if j < 70 then (if j < 62 then (if j = 57 then 0x3178f41d3cd9105557ff59d24ff53733376 else 0) else (if j = 62 then 0x31fbf2c572edcd3553ff50cc0f7d69327ec else 0)) else (if j < 71 then (if j = 70 then 0x173ac31f9c380db7abf848fd54656622fff else 0) else (if j = 71 then 0x35bff30f3d450db9e399583a218dbe3c3ed else 0)))) else (if j < 172 then (if j < 141 then (if j < 122 then (if j = 105 then 0x7cbff5ba40d5939c1cbc53d75e354be1cdd else 0) else (if j = 122 then 0x76c094ed5423fff4bfb34a0e85b3f3313cd else 0)) else (if j < 158 then (if j = 141 then 0x803fcffd1bd450b640f9c80c7eacba64a22 else 0) else (if j = 158 then 0x588123917939bff417ba334e987fa53cf93 else 0))) else (if j < 184 then (if j < 178 then (if j = 172 then 0x1db8b567631512087bb13abf81b12f613ff else 0) else (if j = 178 then 0x863ffee130d552a694f4dad01d51094aa0b else 0)) else (if j < 193 then (if j = 184 then 0x873ff55676ca511ca0d27311ff7d38d28b3 else 0) else (if j < 197 then (if j = 193 then 0x2539a45535e451a433ff43d0dfd1274b79d else 0) else (if j = 197 then 0x7cfaf63e94c5d10bc4c46d54effd4cc2ca7 else 0)))))) else (if j < 291 then (if j < 261 then (if j < 236 then (if j < 222 then (if j = 211 then 0x837ff5a5ddd711ed20f7648dfde14dd357d else 0) else (if j = 222 then 0x7c3e456699d4923cf85b5858dffd2ae704c else 0)) else (if j < 259 then (if j = 236 then 0x907ffff177cb09d6d90fd24b0c48eb5b29e else 0) else (if j = 259 then 0x500083c16248fff3b7a02893284f9545770 else 0))) else (if j < 267 then (if j < 263 then (if j = 261 then 0x3e7fb28181e58cc5ffff644d4f317b1fbd5 else 0) else (if j = 263 then 0x387664316dd550b543d8558f0ffd554bb38 else 0)) else (if j < 275 then (if j = 267 then 0x867fff4149ddd4565497e94c7f953a40175 else 0) else (if j < 288 then (if j = 275 then 0x3f8753216449bff4bf7f2a1658f74634f9c else 0) else (if j = 288 then 0x2abff2cb5f4d90973fe25ab684cd991cff0 else 0))))) else (if j < 322 then (if j < 312 then (if j < 292 then (if j = 291 then 0x2bf904493ce60f1583c947d2ede56b347ff else 0) else (if j = 292 then 0x343903772839d18a037b547821c598493ff else 0)) else (if j < 321 then (if j = 312 then 0x46bf2241a3e34af64bff6347ffc9ad30795 else 0) else (if j = 321 then 0x8b3ffee1a1cf0c0740dbd70c2d3d3a4723d else 0))) else (if j < 364 then (if j < 353 then (if j = 322 then 0x283ec23b3e3c90e8d7ff59fdc26925427f6 else 0) else (if j = 353 then 0x8e7fffd54de05215acb1dec9fed0df54a01 else 0)) else (if j < 381 then (if j = 364 then 0x82fff4c621e1122e0c865bd08f2107ecd07 else 0) else (if j < 395 then (if j = 381 then 0x33fcb38d71e64cf53ff4494a2ffd7f48b99 else 0) else (if j = 395 then 0x5144c55d0f3afff477932f97d69f91313ca else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j < 353 then (if j < 330 then (if j = 279 then 0x8000175959b5e1641adeb3d3576adb47a28 else 0) else (if j = 330 then 0x800019bdda6fd6177eb8931bb542805ceb6 else 0)) else (if j < 354 then (if j = 353 then 0x80001706728361672ddf7fdf56929c751f8 else 0) else (if j = 354 then 0x800015e1b98420a6daff7f9fa586986f651 else 0))) else (if j < 404 then (if j < 381 then (if j = 374 then 0x80001c31d17554a9f189b81db62a106e1f2 else 0) else (if j = 381 then 0x80001a9a63765ef6d17a99a0e6065d70dec else 0)) else (if j < 405 then (if j = 404 then 0x803ff35efe2fd45e02a6b8ddbac5e828209 else 0) else (if j = 405 then 0x803ff800efb85645cf59729247271369e8f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 235 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 235 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 235 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 235 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 235 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 235 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 235 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 235 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 235 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 235 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 235 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 235 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 235 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 235 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 235 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 235 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 235 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 235 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 235 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 235 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 235 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 235 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 235 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 235 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 235 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 235 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 235. -/
theorem checked : Rows 235 236 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row235

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
