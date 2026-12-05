import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row058

private def orth (j : Nat) : Nat := (if j < 197 then (if j < 71 then (if j < 46 then (if j < 22 then (if j = 7 then 0x907ffebd54dedb85e051f84f4e655244d2c else 0) else (if j < 45 then (if j = 22 then 0x6c0016fd0f497a82bbb723d7a4978952bff else 0) else (if j = 45 then 0x6b3b4a7ff5413e20fc74239c8cd382176c else 0))) else (if j < 62 then (if j < 57 then (if j = 46 then 0x7cbe8e2cfbd5a125fc92d8515ffd125cd06 else 0) else (if j = 57 then 0x273415910fca14a473ff4b17ffb11046f3f else 0)) else (if j < 70 then (if j = 62 then 0x2a76845550d752c44fff4412af21494579f else 0) else (if j = 70 then 0xc70b363ff4c8df4bfe9423b27515e19bae else 0)))) else (if j < 158 then (if j < 105 then (if j = 71 then 0x133aa327ff488c05d7e2423e94758622be2 else 0) else (if j < 122 then (if j = 105 then 0x773ff6d994cf549e10ad45d4fde511e2986 else 0) else (if j = 122 then 0x918016d5062dbc8413c34692c377fe41bd9 else 0))) else (if j < 184 then (if j < 172 then (if j = 158 then 0x71c0154528493b8367d22952967fb052b99 else 0) else (if j = 172 then 0x870054bea2ed1d47bcf2fbff4f51747fd0 else 0)) else (if j < 193 then (if j = 184 then 0x813ff659c9c9110eb4c165cfcf48f7d694a else 0) else (if j = 193 then 0x1ff385c51dcb97334fff37179f410b5f752 else 0))))) else (if j < 288 then (if j < 259 then (if j < 211 then (if j = 197 then 0x78fb06c1f9c8908ddcb75ed20ffd1cc9525 else 0) else (if j < 222 then (if j = 211 then 0x7bbff6c952ce921f04e05b4d9d810dd020d else 0) else (if j = 222 then 0x79be9625e9d9516efc5543d51ffcfbef8e7 else 0))) else (if j < 263 then (if j < 261 then (if j = 259 then 0x6b00159d0e59ba830bbb2017861f8d6176e else 0) else (if j = 261 then 0x31fa746950d09184fbff53d49ee94837389 else 0)) else (if j < 275 then (if j = 263 then 0x2d72952d46c754e443f446d41ffd3458b0f else 0) else (if j = 275 then 0x4f00a478fa4b7ff3c3cc125806fb8b3fbf0 else 0)))) else (if j < 322 then (if j < 292 then (if j < 291 then (if j = 288 then 0x14f7133bff589063c7da4d3717d97e0fba9 else 0) else (if j = 291 then 0x1ab6259104d992d41bff3397ce4d3341be9 else 0)) else (if j < 312 then (if j = 292 then 0x18b3a353cd3f8f16d3bb43bbf41566327ff else 0) else (if j = 312 then 0x3cb983f57eca10a553ff54cfdf4d8445344 else 0))) else (if j < 381 then (if j < 364 then (if j = 322 then 0x117682bbcf46113567ff4efdc5a50b2efbb else 0) else (if j = 364 then 0x7c3ff5bd9ede917f9c7b53ce5f04dae8190 else 0)) else (if j < 395 then (if j = 381 then 0x2c76f4d95ccb92a45fff3d913f95645934b else 0) else (if j = 395 then 0x664016e4b13d3f43cfbb2519c48fc53b3fd else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 381 then (if j < 353 then (if j = 330 then 0x800019260777553702c07f6374d6546d68e else 0) else (if j < 374 then (if j = 353 then 0x8000170a81795e17ce045ee645164c8aa65 else 0) else (if j = 374 then 0x80001b99f67915b9d96fa0230635cc7f9f8 else 0))) else (if j < 404 then (if j < 403 then (if j = 381 then 0x80001a26897adc47895d806695162888a08 else 0) else (if j = 403 then 0x8000195eeb815cd30a2a812855ce306fe14 else 0)) else (if j < 405 then (if j = 404 then 0x803ff386a63b162e0aaaba5ee949be45e02 else 0) else (if j = 405 then 0x803ff97d12b957645321575c65eb0672e92 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 58 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 58 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 58 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 58 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 58 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 58 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 58 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 58 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 58 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 58 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 58 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 58 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 58 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 58 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 58 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 58 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 58 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 58 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 58 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 58 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 58 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 58 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 58 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 58 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 58 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 58 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 58. -/
theorem checked : Rows 58 59 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row058

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
