import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row327
private def orth (j : Nat) : Nat := (if j < 393 then (if j = 328 then 0x9e411f6ccfee5a1538aeffd01f150e36155 else 0) else (if j = 393 then 0x65d6effc67323703927ff98df4ceff25275 else 0))
private def unbiased (j : Nat) : Nat := (if j < 370 then (if j < 357 then (if j < 351 then (if j < 340 then (if j = 337 then 0x803e967fff69dbb73134a33ef73d644992c else 0) else (if j = 340 then 0x800017ea038f5ac74a49d8213946053316b else 0)) else (if j < 354 then (if j = 351 then 0x803ff9992a4d5e35ebde94b135358a342f4 else 0) else (if j = 354 then 0x803ff6f52e5a2d4802d9be1dcb41646ad4c else 0))) else (if j < 359 then (if j < 358 then (if j = 357 then 0x803ff42cd3d573588178a7e86ee42e7252b else 0) else (if j = 358 then 0x803d476bff5e1578f11c957d873d8f48d52 else 0)) else (if j < 367 then (if j = 359 then 0x803ff71573ac1ecbf1309ca7d76a2425e7d else 0) else (if j = 367 then 0x803ff50264f219b72d2eea172f264f1547a else 0)))) else (if j < 394 then (if j < 379 then (if j < 371 then (if j = 370 then 0x8000188a19a1d735d655a52508a98a50626 else 0) else (if j = 371 then 0x803e2ffe165099a43601f85657be364fd56 else 0)) else (if j < 391 then (if j = 379 then 0x80001de622230d3aca54bba6fbfc0e8ad6a else 0) else (if j = 391 then 0x8036cdf9f81d9c180e50ffd97a25c343910 else 0))) else (if j < 402 then (if j < 396 then (if j = 394 then 0x803ff76bd973d6a7d91e77fc56917b6859c else 0) else (if j = 396 then 0x803ffcb17d981a3b687bc89f2316318c5c5 else 0)) else (if j < 406 then (if j = 402 then 0x803ff76eb98dd22b5d3cc41ec4f203875aa else 0) else (if j = 406 then 0x80001606808a4b3b8a4267a51af51871e74 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 327 orth unbiased (327 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 327 orth unbiased (327 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 327 orth unbiased (327 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 327 orth unbiased (327 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 327 orth unbiased (327 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 1 (fun d => checkPair 327 orth unbiased (327 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 327 pass both released edge tests. -/
theorem checked : Rows 327 328 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row327

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
