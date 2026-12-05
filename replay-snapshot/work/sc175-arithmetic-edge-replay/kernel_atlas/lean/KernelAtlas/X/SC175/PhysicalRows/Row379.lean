import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row379

private def orth (j : Nat) : Nat := (if j < 367 then (if j = 366 then 0xaaa6f3f33e3919e9b2d87bee200565da260 else 0) else (if j < 385 then (if j = 367 then 0x88192ace2c6193f7827cb9ea4005a4aca1e else 0) else (if j = 385 then 0x6fe01862ab7245e7c726c2e65005679fea8 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 218 then (if j < 104 then (if j < 63 then (if j < 19 then (if j < 15 then (if j < 9 then (if j = 2 then 0x8034d48adf9799960e85af76d005e49dd7a else 0) else (if j = 9 then 0x803ff56b4a50533cf9ab6ffec059a0fe0a8 else 0)) else (if j < 18 then (if j = 15 then 0x800017de41942495d5b9b872209e5da1cf2 else 0) else (if j = 18 then 0x8000176dec892357c1f086f430b608cf131 else 0))) else (if j < 24 then (if j < 23 then (if j = 19 then 0x803ff8371b2c4e7c961a553dc1da07fec57 else 0) else (if j = 23 then 0x80063895926064490244b465900670b5d8f else 0)) else (if j < 44 then (if j = 24 then 0x80001642298de4086db67db6606e2adacf3 else 0) else (if j = 44 then 0x803f2503455519dcb95c7d7b40055ffb10b else 0)))) else (if j < 92 then (if j < 79 then (if j < 72 then (if j = 63 then 0x803b7467206fd9dc754e833c100563e8d2c else 0) else (if j = 72 then 0x8037c92b354e6be59d2377bff41dba92918 else 0)) else (if j < 87 then (if j = 79 then 0x800018da5c855a4741e5932d13359ba0df8 else 0) else (if j = 87 then 0x800017ba388f626639eab670a08a57a8902 else 0))) else (if j < 97 then (if j < 95 then (if j = 92 then 0x803d7bd0af2b7408e239e5f052af0b6b401 else 0) else (if j = 95 then 0x803ffcc0ae4f764635f5ebeb80972484040 else 0)) else (if j < 98 then (if j = 97 then 0x803ff3b6d936bb09e93668ac2367d999485 else 0) else (if j = 98 then 0x800017694a94a8b87de07ce5321a14bea26 else 0))))) else (if j < 159 then (if j < 138 then (if j < 129 then (if j < 118 then (if j = 104 then 0x8037d8b77247a7b455b37dfff365d28953a else 0) else (if j = 118 then 0x80373c023b575a3a9d1ddda33005bc9d625 else 0)) else (if j < 131 then (if j = 129 then 0x800016a54c9165c9521576a582d617c25f9 else 0) else (if j = 131 then 0x8000196e5691d6462e1a9d2ee321739c9f1 else 0))) else (if j < 141 then (if j < 139 then (if j = 138 then 0x8000174e57881fe73de9ab3020ba5ca752a else 0) else (if j = 139 then 0x800018ee889b91b68a129eefb2216a9aa2d else 0)) else (if j < 157 then (if j = 141 then 0x8036a3fdcf9eb3239e9f72a490072eced83 else 0) else (if j = 157 then 0x803ffc90d7e56af358ea71f3097154b0c96 else 0)))) else (if j < 176 then (if j < 162 then (if j < 160 then (if j = 159 then 0x8000171dec94e057b20a8db2805a00d6d32 else 0) else (if j = 160 then 0x8035b486dba216059ab6ab383005e2a1d68 else 0)) else (if j < 173 then (if j = 162 then 0x803d1b013a6423ae1cb6691fc2e553ffe54 else 0) else (if j = 173 then 0x800017f2198f60e6ede5b0ae70f25da9918 else 0))) else (if j < 189 then (if j < 178 then (if j = 176 then 0x803dfc41b26534b4ad34e0de40071f9751b else 0) else (if j = 178 then 0x8034e5e97e982e64ba947ea6f00706c3583 else 0)) else (if j < 201 then (if j = 189 then 0x80001852759196272207966d829d8b9ee24 else 0) else (if j < 205 then (if j = 201 then 0x803a93cb107d5efc21138f3830052ae2d8c else 0) else (if j = 205 then 0x80001592319661d885d385b5000e22e4ce2 else 0))))))) else (if j < 314 then (if j < 271 then (if j < 255 then (if j < 251 then (if j < 239 then (if j = 218 then 0x800085b2419ae17789ef8033e0062ce3d06 else 0) else (if j = 239 then 0x803f57630640cb7d1a225b3ff14610f7c56 else 0)) else (if j < 253 then (if j = 251 then 0x803ff99cf1552ec367906ba5811968b477b else 0) else (if j = 253 then 0x800018e25d9017a721e997eda30185a15fd else 0))) else (if j < 258 then (if j < 257 then (if j = 255 then 0x803461825567f33a25f0d2702004f5bedc4 else 0) else (if j = 257 then 0x80001739808be6e84a047e65b28e16b7615 else 0)) else (if j < 267 then (if j = 258 then 0x803fff6cb2b48f05a249fe6f73318b800b9 else 0) else (if j = 267 then 0x8035458d3f95b014c2d781e5d00734b9d80 else 0)))) else (if j < 290 then (if j < 283 then (if j < 272 then (if j = 271 then 0x803a297b6b37a9f49994787ff41dbc8d928 else 0) else (if j = 272 then 0x800016463b8ee367b1d77c36300a2fded00 else 0)) else (if j < 284 then (if j = 283 then 0x803af40af8815bdc75278a3810055cdc588 else 0) else (if j = 284 then 0x800588bd6e65a379264db025600678b898e else 0))) else (if j < 305 then (if j < 304 then (if j = 290 then 0x803ff4de74f1090c40f18663976a5da60df else 0) else (if j = 304 then 0x803a2d026e4fd43b88eeef9fb0059c92a60 else 0)) else (if j < 308 then (if j = 305 then 0x803f5cc5db80339360e3d75750075195187 else 0) else (if j = 308 then 0x8000164a278ca418e19b702c453a14b354d else 0))))) else (if j < 343 then (if j < 327 then (if j < 319 then (if j < 315 then (if j = 314 then 0x8000168e1d92e167fddf78adf37a07c1156 else 0) else (if j = 315 then 0x803ffd14be48b30711e8d6672337476588b else 0)) else (if j < 322 then (if j = 319 then 0x803ffc2cbc27f378da2de36f42871c6a818 else 0) else (if j = 322 then 0x803c43416fb7d3fd963e7fe752820affce2 else 0))) else (if j < 339 then (if j < 337 then (if j = 327 then 0x80001bba6fbfc0e8ad6ade622230d3aca54 else 0) else (if j = 337 then 0x803ff32e813efbd95da659281557b18b4e9 else 0)) else (if j < 340 then (if j = 339 then 0x803fd7f5a9476a4267ff62e222118aaa39d else 0) else (if j = 340 then 0x803da6670a4dd37d35a26bfff039c1f1cbd else 0)))) else (if j < 380 then (if j < 354 then (if j < 346 then (if j = 343 then 0x80001832548a20e6adbfad6fa1466ba3d06 else 0) else (if j = 346 then 0x800018022f92a2d62dcfa9a7f4b24988146 else 0)) else (if j < 362 then (if j = 354 then 0x803f34913ca835e28aff75a050078dc0d95 else 0) else (if j = 362 then 0x8000184e4b8ea455b5b7a8a7f5067076555 else 0))) else (if j < 397 then (if j < 388 then (if j = 380 then 0x8000181d97596549be3bb31e52766e9edc9 else 0) else (if j = 388 then 0x803b831b58a05d23f692bf77f005bf829ba else 0)) else (if j < 398 then (if j = 397 then 0x800019c527811a9a9e149499e7c594b71af else 0) else (if j < 406 then (if j = 398 then 0x803b340a567524cffc88ab62e0a159da23d else 0) else (if j = 406 then 0x803ff5b55fb2cb8ed5fc68dd65da56eb50e else 0))))))))

private theorem window0 : allNat 16 (fun d => checkPair 379 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 379 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 379 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 379 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 379 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 379 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 379 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 379 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 379 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 379 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 379 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 379 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 379 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 379 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 379 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 379 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 379 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 379 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 379 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 379 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 379 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 379 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 379 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 379 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 379 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 379 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 379. -/
theorem checked : Rows 379 380 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row379

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
