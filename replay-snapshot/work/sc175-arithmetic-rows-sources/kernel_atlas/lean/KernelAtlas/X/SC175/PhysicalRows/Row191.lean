import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row191

private def orth (j : Nat) : Nat := (if j < 182 then (if j < 105 then (if j < 45 then (if j < 6 then (if j = 4 then 0x2539c095659cb595874b339145e3c7383ff else 0) else (if j < 12 then (if j = 6 then 0x3438fffcfa5e76f3d92af35353ffb1594e9 else 0) else (if j = 12 then 0x3bb89ffcc869b5a3d145ebda5467b154891 else 0))) else (if j < 71 then (if j < 70 then (if j = 45 then 0x6ac2e207a550f296a1c66075d2bfff4c143 else 0) else (if j = 70 then 0x6dc012339f4c750655bf7039b343ac4bcfa else 0)) else (if j < 83 then (if j = 71 then 0x534021b7ff5cb304b5c47bfa3167af44d53 else 0) else (if j = 83 then 0x827fff38e4c152d479fdf1981e54d454500 else 0)))) else (if j < 157 then (if j < 118 then (if j < 111 then (if j = 105 then 0x7d7f2f7d14458fcfd904ffca64f989ee8db else 0) else (if j = 111 then 0x257c924993857783c75d5a57434fff40750 else 0)) else (if j < 145 then (if j = 118 then 0x38b5effd0860f144bd32d29924bfdb4bceb else 0) else (if j = 145 then 0x38756ffd1160b1846d3bc9150393fb57d4c else 0))) else (if j < 172 then (if j < 168 then (if j = 157 then 0x87fe4ec101d950b389fdffd3be44da670bf else 0) else (if j = 168 then 0x903fffb8c2dcd44301daf1972ea93a6245b else 0)) else (if j < 180 then (if j = 172 then 0x8c018007b36db48631c255be9207eb674b7 else 0) else (if j = 180 then 0x7ebfffad1fcdd474e93ed9174e9d90444df else 0))))) else (if j < 225 then (if j < 203 then (if j < 184 then (if j = 182 then 0x903fffbce5de97a3b14ade18be11c361031 else 0) else (if j < 197 then (if j = 184 then 0x7e7fff1cb64f14df8d17e8479551fde3907 else 0) else (if j = 197 then 0x72fffee84066568f3539dbc8b3d67ada52e else 0))) else (if j < 222 then (if j < 211 then (if j = 203 then 0x15b6705d887b776563a655146447ff29bb0 else 0) else (if j = 211 then 0x733fffb13444531fa0b6fa86355198e5532 else 0)) else (if j < 224 then (if j = 222 then 0x843fffbca556cfff8132e60de359eff6cea else 0) else (if j = 224 then 0x817fffe102e31043bd87eed2bf4d6f4fc98 else 0)))) else (if j < 304 then (if j < 288 then (if j < 270 then (if j = 225 then 0x29f71ffd0759b66504ecf1d455279b454fb else 0) else (if j = 270 then 0x42f81ffce36e3163f953cd9a9393de5bcf0 else 0)) else (if j < 292 then (if j = 288 then 0x4bc01243eb45345551d87b34d25ff63815a else 0) else (if j = 292 then 0x6a401133b86933f4c5e884fb524f78570d1 else 0))) else (if j < 330 then (if j < 322 then (if j = 304 then 0x32350ffd474b31350d38d0518513db4d551 else 0) else (if j = 322 then 0x6100105ffa53b7d589c173bb71fbfe458ea else 0)) else (if j < 364 then (if j = 330 then 0x7cffff8cf151d02f550fed0744562ce6cfb else 0) else (if j = 364 then 0x7dbfffc12f4c525ee8d1e40b6421a9f1d41 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 373 then (if j = 364 then 0x800016264291232829b68f6898018f805aa else 0) else (if j < 385 then (if j = 373 then 0x800015c2f261da9a39e082e49611af9ae0e else 0) else (if j = 385 then 0x800015ce727f8e4922f1839c55b2409921c else 0))) else (if j < 403 then (if j = 397 then 0x803ff21aa767621cddddbf589b957067588 else 0) else (if j < 406 then (if j = 403 then 0x800019933282d6d3262a79aea82d817a9bb else 0) else (if j = 406 then 0x80001935b1ab88dada128b1a391d7d9860c else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 191 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 191 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 191 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 191 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 191 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 191 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 191 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 191 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 191 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 191 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 191 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 191 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 191 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 191 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 191 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 191 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 191 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 191 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 191 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 191 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 191 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 191 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 191 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 191 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 191 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 191 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 191. -/
theorem checked : Rows 191 192 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row191

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
