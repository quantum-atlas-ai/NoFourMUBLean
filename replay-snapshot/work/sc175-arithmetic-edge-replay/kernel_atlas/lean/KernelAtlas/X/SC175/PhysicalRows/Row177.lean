import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row177

private def orth (j : Nat) : Nat := (if j < 180 then (if j < 100 then (if j < 70 then (if j < 12 then (if j < 6 then (if j = 4 then 0xbf263352f4dfbd587af6b51749b6f2a3ff else 0) else (if j = 6 then 0x2275deb50739bdd56530ffce24b38e47d45 else 0)) else (if j < 45 then (if j = 12 then 0x28772eccc8447ec4e550ffd504e397418dd else 0) else (if j = 45 then 0x7983730f6c3c75e81d7c4976046fff3fd62 else 0))) else (if j < 80 then (if j < 71 then (if j = 70 then 0x7d00134b802dfac79566563a450bc83751c else 0) else (if j = 71 then 0x628012e7ce42b9164d4b62baa39fce2b16c else 0)) else (if j < 83 then (if j = 80 then 0x7ad3b57c277cd583ce8b4fe3df8e273b3 else 0) else (if j = 83 then 0x79bffe48dee0cbc639c5fd121e8d443b916 else 0)))) else (if j < 145 then (if j < 111 then (if j < 105 then (if j = 100 then 0xb354335115c7d042bd85f15a33bff297b7 else 0) else (if j = 105 then 0x7efffe8da448cc9e094bf0d105a144e8cdf else 0)) else (if j < 118 then (if j = 111 then 0x7f6646532377e63cfff9415c23fa42e769 else 0) else (if j = 118 then 0x1bf66f8cf4337c45a92deb5314d7ff32525 else 0))) else (if j < 168 then (if j < 157 then (if j = 145 then 0x21f45f150f3779e5e538d98f73f3ff45d90 else 0) else (if j = 157 then 0x7f7c2dc102ef8b6581baffcffdf94b544e9 else 0)) else (if j < 172 then (if j = 168 then 0x867ffec8aefa8c052dacfc116e8d8b51c85 else 0) else (if j = 172 then 0x9c8130aba24fb937c1743a7ef367ff5e4d7 else 0))))) else (if j < 224 then (if j < 197 then (if j < 184 then (if j < 182 then (if j = 180 then 0x747ffe7d1ceb0ca6b522e2528e65eb31d03 else 0) else (if j = 182 then 0x84bffe68dafa4f95e132e612ddce0355071 else 0)) else (if j < 185 then (if j = 184 then 0x823ffdb56753531d2165d0113601b7d8914 else 0) else (if j = 185 then 0xc687800775e9c7c9e9ec6b3a1d41c03dcad else 0))) else (if j < 211 then (if j < 203 then (if j = 197 then 0x79fffdf90d6592dc559cc514146219d5924 else 0) else (if j = 203 then 0x22e33cd36327c2537ff8f55433b911e398 else 0)) else (if j < 222 then (if j = 211 then 0x73fffe4dcd4b531d20fae24e363d69d3d4d else 0) else (if j = 222 then 0x88fffec952554b2d699bd49613e98ff8ce2 else 0)))) else (if j < 288 then (if j < 265 then (if j < 225 then (if j = 224 then 0x77ff6ef4efffc835cd5ff5cf2eddc4400bc else 0) else (if j = 225 then 0x16f3ce6919327f163d03ffcf05c7833055c else 0)) else (if j < 270 then (if j = 265 then 0xb7ce3052b5f7eb45f964e50444bf42fbff else 0) else (if j = 270 then 0x243abfb4b145bda4d93df053c35fff47511 else 0))) else (if j < 304 then (if j < 292 then (if j = 288 then 0x5d41639f9f303916e171607554a7ff23177 else 0) else (if j = 292 then 0x7840127799483a5611816cbbb44b983e0f1 else 0)) else (if j < 322 then (if j = 304 then 0x13754fb949147c762d25e9caa52fff36d8a else 0) else (if j < 373 then (if j = 322 then 0x7180517fc53dfb57096e5dbb93afff37d07 else 0) else (if j = 373 then 0x733ffe2937f7cd7698e4ea0e6d82204ccbf else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 330 then (if j < 304 then (if j = 270 then 0x80001585feaf9e664a6b7a63fa79bc611fa else 0) else (if j = 304 then 0x800016c6ab7a1a892dc87ae79965c26f9c2 else 0)) else (if j < 397 then (if j = 330 then 0x8000172a5a9713b6d69077e57975e65aa1e else 0) else (if j < 403 then (if j = 397 then 0x803ff3732b565c0cc5afa8dccc45ff2e5c8 else 0) else (if j = 403 then 0x8000181324979862f6366fe8e8e1dc6460f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 177 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 177 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 177 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 177 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 177 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 177 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 177 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 177 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 177 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 177 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 177 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 177 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 177 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 177 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 177 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 177 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 177 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 177 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 177 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 177 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 177 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 177 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 177 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 177 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 177 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 177 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 177. -/
theorem checked : Rows 177 178 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row177

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
