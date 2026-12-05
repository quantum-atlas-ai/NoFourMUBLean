import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row266
private def orth (j : Nat) : Nat := (if j < 321 then (if j < 291 then (if j < 288 then (if j = 267 then 0xf479747fff2abeb4a92407be6543876e96a else 0) else (if j = 288 then 0x5a039553f44015dcb52d483195b509ffd51 else 0)) else (if j < 292 then (if j = 291 then 0x73001694fcfb4d9dfd1a57e36c9123e3099 else 0) else (if j < 312 then (if j = 292 then 0x74c01403e048d06e51634f3b53e555ed10c else 0) else (if j = 312 then 0x4145c614bde30d5d7dfe4dd11e090fffd28 else 0)))) else (if j < 354 then (if j < 322 then (if j = 321 then 0xf22e4753b028777485442b7ff5a7504757f else 0) else (if j < 353 then (if j = 322 then 0x65801427da39957e9d394bfc6450fcecd49 else 0) else (if j = 353 then 0xf7b155f3e5337f43c0ee163ff40ba862d75 else 0))) else (if j < 373 then (if j = 354 then 0xf07844bfff38fb83f5392c3a54a7d16ecf6 else 0) else (if j < 406 then (if j = 373 then 0x93c023a3cd54d17437d441bff2756863b68 else 0) else (if j = 406 then 0x6c85f597ff51505c0950506ed5656afdd18 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 354 then (if j = 322 then 0x80001621bb9ce6872a186c1df99e426762b else 0) else (if j = 354 then 0x800017cd3f9a9c0796c07e9df919a478a5b else 0)) else (if j < 404 then (if j = 385 then 0x8000114369a409da3a8c6e61290e348c18f else 0) else (if j < 407 then (if j = 404 then 0x803ff9cd146a86ae76c84f2c26f70d645a6 else 0) else (if j = 407 then 0x803ff8ba75aba3a980153fa07ce5c8839eb else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 266 orth unbiased (266 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 266 orth unbiased (266 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 266 orth unbiased (266 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 266 orth unbiased (266 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 266 orth unbiased (266 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 266 orth unbiased (266 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 266 orth unbiased (266 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 266 orth unbiased (266 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 14 (fun d => checkPair 266 orth unbiased (266 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 266 pass both released edge tests. -/
theorem checked : Rows 266 267 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
end Row266

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
