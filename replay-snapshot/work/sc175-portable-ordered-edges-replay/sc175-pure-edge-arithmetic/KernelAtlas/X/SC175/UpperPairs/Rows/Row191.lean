import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row191
private def orth (j : Nat) : Nat := (if j < 270 then (if j < 222 then (if j < 203 then (if j = 197 then 0x72fffee84066568f3539dbc8b3d67ada52e else 0) else (if j < 211 then (if j = 203 then 0x15b6705d887b776563a655146447ff29bb0 else 0) else (if j = 211 then 0x733fffb13444531fa0b6fa86355198e5532 else 0))) else (if j < 224 then (if j = 222 then 0x843fffbca556cfff8132e60de359eff6cea else 0) else (if j < 225 then (if j = 224 then 0x817fffe102e31043bd87eed2bf4d6f4fc98 else 0) else (if j = 225 then 0x29f71ffd0759b66504ecf1d455279b454fb else 0)))) else (if j < 304 then (if j < 288 then (if j = 270 then 0x42f81ffce36e3163f953cd9a9393de5bcf0 else 0) else (if j < 292 then (if j = 288 then 0x4bc01243eb45345551d87b34d25ff63815a else 0) else (if j = 292 then 0x6a401133b86933f4c5e884fb524f78570d1 else 0))) else (if j < 330 then (if j < 322 then (if j = 304 then 0x32350ffd474b31350d38d0518513db4d551 else 0) else (if j = 322 then 0x6100105ffa53b7d589c173bb71fbfe458ea else 0)) else (if j < 364 then (if j = 330 then 0x7cffff8cf151d02f550fed0744562ce6cfb else 0) else (if j = 364 then 0x7dbfffc12f4c525ee8d1e40b6421a9f1d41 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 373 then (if j = 364 then 0x800016264291232829b68f6898018f805aa else 0) else (if j < 385 then (if j = 373 then 0x800015c2f261da9a39e082e49611af9ae0e else 0) else (if j = 385 then 0x800015ce727f8e4922f1839c55b2409921c else 0))) else (if j < 403 then (if j = 397 then 0x803ff21aa767621cddddbf589b957067588 else 0) else (if j < 406 then (if j = 403 then 0x800019933282d6d3262a79aea82d817a9bb else 0) else (if j = 406 then 0x80001935b1ab88dada128b1a391d7d9860c else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 191 orth unbiased (191 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 9 (fun d => checkPair 191 orth unbiased (191 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 191 pass both released edge tests. -/
theorem checked : Rows 191 192 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row191

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
