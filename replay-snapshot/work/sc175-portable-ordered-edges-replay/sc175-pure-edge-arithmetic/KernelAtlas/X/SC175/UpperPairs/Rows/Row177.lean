import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row177
private def orth (j : Nat) : Nat := (if j < 224 then (if j < 197 then (if j < 184 then (if j < 182 then (if j = 180 then 0x747ffe7d1ceb0ca6b522e2528e65eb31d03 else 0) else (if j = 182 then 0x84bffe68dafa4f95e132e612ddce0355071 else 0)) else (if j < 185 then (if j = 184 then 0x823ffdb56753531d2165d0113601b7d8914 else 0) else (if j = 185 then 0xc687800775e9c7c9e9ec6b3a1d41c03dcad else 0))) else (if j < 211 then (if j < 203 then (if j = 197 then 0x79fffdf90d6592dc559cc514146219d5924 else 0) else (if j = 203 then 0x22e33cd36327c2537ff8f55433b911e398 else 0)) else (if j < 222 then (if j = 211 then 0x73fffe4dcd4b531d20fae24e363d69d3d4d else 0) else (if j = 222 then 0x88fffec952554b2d699bd49613e98ff8ce2 else 0)))) else (if j < 288 then (if j < 265 then (if j < 225 then (if j = 224 then 0x77ff6ef4efffc835cd5ff5cf2eddc4400bc else 0) else (if j = 225 then 0x16f3ce6919327f163d03ffcf05c7833055c else 0)) else (if j < 270 then (if j = 265 then 0xb7ce3052b5f7eb45f964e50444bf42fbff else 0) else (if j = 270 then 0x243abfb4b145bda4d93df053c35fff47511 else 0))) else (if j < 304 then (if j < 292 then (if j = 288 then 0x5d41639f9f303916e171607554a7ff23177 else 0) else (if j = 292 then 0x7840127799483a5611816cbbb44b983e0f1 else 0)) else (if j < 322 then (if j = 304 then 0x13754fb949147c762d25e9caa52fff36d8a else 0) else (if j < 373 then (if j = 322 then 0x7180517fc53dfb57096e5dbb93afff37d07 else 0) else (if j = 373 then 0x733ffe2937f7cd7698e4ea0e6d82204ccbf else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 330 then (if j < 304 then (if j = 270 then 0x80001585feaf9e664a6b7a63fa79bc611fa else 0) else (if j = 304 then 0x800016c6ab7a1a892dc87ae79965c26f9c2 else 0)) else (if j < 397 then (if j = 330 then 0x8000172a5a9713b6d69077e57975e65aa1e else 0) else (if j < 403 then (if j = 397 then 0x803ff3732b565c0cc5afa8dccc45ff2e5c8 else 0) else (if j = 403 then 0x8000181324979862f6366fe8e8e1dc6460f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 177 orth unbiased (177 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 7 (fun d => checkPair 177 orth unbiased (177 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 177 pass both released edge tests. -/
theorem checked : Rows 177 178 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row177

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
