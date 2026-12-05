import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row235
private def orth (j : Nat) : Nat := (if j < 292 then (if j < 267 then (if j < 261 then (if j < 259 then (if j = 236 then 0x907ffff177cb09d6d90fd24b0c48eb5b29e else 0) else (if j = 259 then 0x500083c16248fff3b7a02893284f9545770 else 0)) else (if j < 263 then (if j = 261 then 0x3e7fb28181e58cc5ffff644d4f317b1fbd5 else 0) else (if j = 263 then 0x387664316dd550b543d8558f0ffd554bb38 else 0))) else (if j < 288 then (if j < 275 then (if j = 267 then 0x867fff4149ddd4565497e94c7f953a40175 else 0) else (if j = 275 then 0x3f8753216449bff4bf7f2a1658f74634f9c else 0)) else (if j < 291 then (if j = 288 then 0x2abff2cb5f4d90973fe25ab684cd991cff0 else 0) else (if j = 291 then 0x2bf904493ce60f1583c947d2ede56b347ff else 0)))) else (if j < 353 then (if j < 321 then (if j < 312 then (if j = 292 then 0x343903772839d18a037b547821c598493ff else 0) else (if j = 312 then 0x46bf2241a3e34af64bff6347ffc9ad30795 else 0)) else (if j < 322 then (if j = 321 then 0x8b3ffee1a1cf0c0740dbd70c2d3d3a4723d else 0) else (if j = 322 then 0x283ec23b3e3c90e8d7ff59fdc26925427f6 else 0))) else (if j < 381 then (if j < 364 then (if j = 353 then 0x8e7fffd54de05215acb1dec9fed0df54a01 else 0) else (if j = 364 then 0x82fff4c621e1122e0c865bd08f2107ecd07 else 0)) else (if j < 395 then (if j = 381 then 0x33fcb38d71e64cf53ff4494a2ffd7f48b99 else 0) else (if j = 395 then 0x5144c55d0f3afff477932f97d69f91313ca else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j < 353 then (if j < 330 then (if j = 279 then 0x8000175959b5e1641adeb3d3576adb47a28 else 0) else (if j = 330 then 0x800019bdda6fd6177eb8931bb542805ceb6 else 0)) else (if j < 354 then (if j = 353 then 0x80001706728361672ddf7fdf56929c751f8 else 0) else (if j = 354 then 0x800015e1b98420a6daff7f9fa586986f651 else 0))) else (if j < 404 then (if j < 381 then (if j = 374 then 0x80001c31d17554a9f189b81db62a106e1f2 else 0) else (if j = 381 then 0x80001a9a63765ef6d17a99a0e6065d70dec else 0)) else (if j < 405 then (if j = 404 then 0x803ff35efe2fd45e02a6b8ddbac5e828209 else 0) else (if j = 405 then 0x803ff800efb85645cf59729247271369e8f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 235 orth unbiased (235 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 235 orth unbiased (235 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 235 orth unbiased (235 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 235 orth unbiased (235 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 235 orth unbiased (235 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 235 orth unbiased (235 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 235 orth unbiased (235 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 235 orth unbiased (235 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 235 orth unbiased (235 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 235 orth unbiased (235 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 13 (fun d => checkPair 235 orth unbiased (235 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 235 pass both released edge tests. -/
theorem checked : Rows 235 236 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row235

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
