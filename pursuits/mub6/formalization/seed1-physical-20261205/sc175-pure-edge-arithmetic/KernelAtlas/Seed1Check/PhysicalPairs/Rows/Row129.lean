import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row129

private def oHint (j : Nat) : Nat := (if j < 325 then (if j < 206 then (if j < 198 then (if j < 151 then (if j < 143 then (if j = 142 then 0x501e8a14ad631f6be26ca4e3c965f6b8001 else 0) else (if j = 143 then 0x519e1a08996321ab7e7aa023898a04b7c01 else 0)) else (if j < 196 then (if j = 151 then 0x521d3a1c8766a03bea75a263c97a03b5c01 else 0) else (if j < 197 then (if j = 196 then 0x4f5eda6cb4661e0bc261a3e39971f4b9c01 else 0) else (if j = 197 then 0x501ef9c4a566209bb276a3648941ecbb401 else 0)))) else (if j < 201 then (if j < 199 then (if j = 198 then 0x509d7a54c4651fab1e6c9fa3e975f8bb801 else 0) else (if j < 200 then (if j = 199 then 0x521db9f89d67e23b0a7a9ca3e98203ba801 else 0) else (if j = 200 then 0x519db9a88465a23bae86a1a46955f9b8c01 else 0))) else (if j < 204 then (if j = 201 then 0x529cca88bb60609afe769d22f9ae0fb8401 else 0) else (if j < 205 then (if j = 204 then 0x529d3a3c8163e1fb6a819de359a20cb7801 else 0) else (if j = 205 then 0x50dd2a94b362de4baa69a2a3199602b7401 else 0))))) else (if j < 319 then (if j < 316 then (if j < 314 then (if j = 206 then 0x4f9dca2c95691fcbbe69a523f951f0b9c01 else 0) else (if j = 314 then 0x8a31684f5532ea08c1083eb1d41a23ffcb4 else 0)) else (if j < 317 then (if j = 316 then 0x8630d903342ea876bda34130440a2dffcbb else 0) else (if j < 318 then (if j = 317 then 0x873138633f3a23b74dbc44b013ca24ffccb else 0) else (if j = 318 then 0x86f14773523fa069d16445f043f215ffccb else 0)))) else (if j < 322 then (if j < 320 then (if j = 319 then 0x8b32e79f5f2ea64999433b3103f22bffcd2 else 0) else (if j < 321 then (if j = 320 then 0x8d7318675726e886fdb93ab043a650ffccc else 0) else (if j = 321 then 0x87b198ef4427e70651e83eeee3be4bffccf else 0))) else (if j < 323 then (if j = 322 then 0x87f1e8534c34a236b60a436eb37a3effcdf else 0) else (if j < 324 then (if j = 323 then 0x87b1f86f3f30252775c13caec3c63cffce9 else 0) else (if j = 324 then 0x86f237b3463ade77fa0845aed3922cffce2 else 0)))))) else (if j < 420 then (if j < 330 then (if j < 327 then (if j < 326 then (if j = 325 then 0x8df478235d2566570deb35af135e5dffcf7 else 0) else (if j = 326 then 0x8c73185b692aa50679f73a2dc32e69ffcf9 else 0)) else (if j < 328 then (if j = 327 then 0x857217af573a5d278e2d462d233e3cffd01 else 0) else (if j < 329 then (if j = 328 then 0x86b2c7bf4b391d97de1f40ae036232ffd09 else 0) else (if j = 329 then 0x81b136eb564299fbf955462f942a03ffcdd else 0)))) else (if j < 417 then (if j < 331 then (if j = 330 then 0x83f266d74844971a2a03482ea39613ffcf8 else 0) else (if j < 416 then (if j = 331 then 0x8732c81f522e22275e033b6cd36a51ffd0f else 0) else (if j = 416 then 0x8c3487db7627a2a71a143bed230a70ffcff else 0))) else (if j < 418 then (if j = 417 then 0x8bf4e76b6d335e176e3f3e6e12ea51ffd11 else 0) else (if j < 419 then (if j = 418 then 0x86b3e727622cdea9c1d53e6e039a3cffcfc else 0) else (if j = 419 then 0x81f2774f493a9a08ba3746ec736e2effd0b else 0))))) else (if j < 767 then (if j < 481 then (if j < 421 then (if j = 420 then 0x9776a66b7e3ee0b9d57c2caad25eb3ffd4b else 0) else (if j = 421 then 0x917705cf923c185bb9a9326aa26e8fffd5c else 0)) else (if j < 486 then (if j = 481 then 0x379e53d867f21418bf7930713abd2affc54 else 0) else (if j < 766 then (if j = 486 then 0x365a936c68ea15a8bf9d242f1b4143ffc6b else 0) else (if j = 766 then 0xab329006788ab097768144e4def6f11c585 else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0xa8328006798f3077da5645a62e92ef2356b else 0) else (if j < 779 then (if j = 778 then 0xa2b440066d9f71470a4746e2ff1b112614b else 0) else (if j = 779 then 0xa931b0068287af178e9447a76e86c32018b else 0))) else (if j < 781 then (if j = 780 then 0x9db3200663a4f0e7323649a46eaefb2ed37 else 0) else (if j < 782 then (if j = 781 then 0xa6750006839231b732553ae58faf081d558 else 0) else (if j = 782 then 0xa37380067795b09776553e281f26ea2653f else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 488 then (if j < 303 then (if j < 296 then (if j < 293 then (if j < 231 then (if j = 229 then 0x80378933ff489ad5d570653ba60162bace3 else 0) else (if j < 232 then (if j = 231 then 0x8036681bff481e96156c66bac65160b74e7 else 0) else (if j = 232 then 0x8035d843ff515e85955d67ba86495fb6ced else 0))) else (if j < 294 then (if j = 293 then 0x80001a0e45935ed4b5d490a9a8223878501 else 0) else (if j < 295 then (if j = 294 then 0x80001aae7a97e6126184956af7ee30734fe else 0) else (if j = 295 then 0x80001a5a60982c22e52f9629e7b6337151d else 0)))) else (if j < 299 then (if j < 297 then (if j = 296 then 0x80001a5e89a070715cfe966b27863170917 else 0) else (if j < 298 then (if j = 297 then 0x80001a2a95a3ed128cda93ead806316e512 else 0) else (if j = 298 then 0x800019b6699e23d44d648f29e842387350e else 0))) else (if j < 301 then (if j < 300 then (if j = 299 then 0x800019fa7596db2509c08eeac8563a760f1 else 0) else (if j = 300 then 0x80001906499d8f779a2988e9f89a457c8e7 else 0)) else (if j < 302 then (if j = 301 then 0x800019de6594a533899f8fea67de3776d0e else 0) else (if j = 302 then 0x800019ea5e8fd76592148daa883e3c7b8eb else 0))))) else (if j < 335 then (if j < 306 then (if j < 304 then (if j = 303 then 0x80001a5e668923b3d1b292ea97d23576104 else 0) else (if j < 305 then (if j = 304 then 0x80001a46a0962883352193ebd7ee326fd01 else 0) else (if j = 305 then 0x8000190e5c969ad60ddc89ea284e4179101 else 0))) else (if j < 333 then (if j < 332 then (if j = 306 then 0x8001281e41a7001ac2758329a8da5181cda else 0) else (if j = 332 then 0x80001a2a7d91a394ad4f936a781e3670d08 else 0)) else (if j < 334 then (if j = 333 then 0x8000193a5198d9c6c9b58ba9687e4175d06 else 0) else (if j = 334 then 0x80001956698ee3158d738de9e8123c74d15 else 0)))) else (if j < 378 then (if j < 336 then (if j = 335 then 0x8000197a6794d0879a008b2a48924478cea else 0) else (if j < 337 then (if j = 336 then 0x800018a257a04cd8c6098669e8d64b784f1 else 0) else (if j = 337 then 0x800019968e976095854592a9b83e3a69d2a else 0))) else (if j < 465 then (if j < 415 then (if j = 378 then 0x800018e14e89e8668a2d775998eaa395d56 else 0) else (if j = 415 then 0x803ffb6d2d86e2355e67ba27967611918a8 else 0)) else (if j < 487 then (if j = 465 then 0x80001865be5d1f2776e58d199655f1a022c else 0) else (if j = 487 then 0x803ff819cff7a066e499921bc4aeac69a84 else 0)))))) else (if j < 501 then (if j < 494 then (if j < 491 then (if j < 489 then (if j = 488 then 0x803ff88e21de6366248e8f99e52ec460a96 else 0) else (if j < 490 then (if j = 489 then 0x803ff90dbcdfa087c8938f9be5069c65a94 else 0) else (if j = 490 then 0x803ff80da5e9a527e47296da3502b162a8b else 0))) else (if j < 492 then (if j = 491 then 0x803ff7ba01d4a6670c9e8a9ab50e9c6baa1 else 0) else (if j < 493 then (if j = 492 then 0x803ff8ae13c423562cfa8a1ae55eb06628c else 0) else (if j = 493 then 0x803ff8b1cdc9e4c754c79419e572bd5e282 else 0)))) else (if j < 497 then (if j < 495 then (if j = 494 then 0x803ff77db3d96436dd178e1bd4de9d70e76 else 0) else (if j < 496 then (if j = 495 then 0x803ff6bddee1a74668e7919a14eab56be7e else 0) else (if j = 496 then 0x803ff7a5b1e82356510796dab4eac667261 else 0))) else (if j < 499 then (if j < 498 then (if j = 497 then 0x803ff7a225c228a5d8f28ed8a57aca62e8a else 0) else (if j = 498 then 0x803ff7fd6ecc6718a0d1929af532906928a else 0)) else (if j < 500 then (if j = 499 then 0x803ff7c545dea4783d02985b64fea468a67 else 0) else (if j = 500 then 0x803ff669c8c9ea56e11d8d5a250e9a72e83 else 0))))) else (if j < 644 then (if j < 637 then (if j < 509 then (if j = 501 then 0x803ff6f1a4cc2a67ace79619054eb66527d else 0) else (if j < 636 then (if j = 509 then 0x800019199051e1d86eab8dd9266e0b9de1b else 0) else (if j = 636 then 0x8000183a8e8e1d050e1a66e8c9395c925e5 else 0))) else (if j < 642 then (if j < 638 then (if j = 637 then 0x80001882749e97f55e2060a849716397dd9 else 0) else (if j = 638 then 0x800018c6b37e9f9569d06b29c9115d8e1e0 else 0)) else (if j < 643 then (if j = 642 then 0x8000183262961955724b6367e9496a945e7 else 0) else (if j = 643 then 0x800017ee36a2d65626585d2739817a9add0 else 0)))) else (if j < 707 then (if j < 645 then (if j = 644 then 0x8000188a51a713b56e615d6759756e989e6 else 0) else (if j < 671 then (if j = 645 then 0x80001902a0871bf50a066a68d9155a8cdf7 else 0) else (if j = 671 then 0x803ff6da45c7edb3cd167e927c99b369269 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x80001796789fd954f6555fe8697161979de else 0) else (if j = 708 then 0x800017de4db29055ba8456e719ad779b9df else 0)) else (if j < 765 then (if j = 709 then 0x800016da3aa4d785d6905c67497d7a9b5d1 else 0) else (if j = 765 then 0x803e66da73533856617647e5397b96a7c01 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 129 oHint uHint (129+k)) 640 14 := by
  decide +kernel


theorem checked : Rows 129 130 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row129

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
