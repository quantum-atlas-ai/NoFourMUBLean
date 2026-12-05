import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row229

private def oHint (j : Nat) : Nat := (if j < 432 then (if j < 427 then (if j < 425 then (if j < 424 then (if j = 423 then 0x5cf08acca368680dcd29a7613ad2b67a001 else 0) else (if j = 424 then 0x586f6b20a061a5fdf547ac9fea52ac84801 else 0)) else (if j < 426 then (if j = 425 then 0x506efbb8965d262e352eb65f0a1a878b001 else 0) else (if j = 426 then 0x60f03a885376e7ad6d6d9ca2eb7eb573801 else 0))) else (if j < 429 then (if j < 428 then (if j = 427 then 0x5faf9adc0e84e6dd417ba1246b46a86fc01 else 0) else (if j = 428 then 0x66f04a30248726bd318a98a48bc6c568c01 else 0)) else (if j < 430 then (if j = 429 then 0x56eedb486965a65dc96aa8209ab29a84c01 else 0) else (if j < 431 then (if j = 430 then 0x55ae2ba02374256dad75ad622a728b81001 else 0) else (if j = 431 then 0x61eebab80189252d0da59d643b26ab7240d else 0))))) else (if j < 436 then (if j < 434 then (if j < 433 then (if j = 432 then 0x5e2f4ad8017fe7bd29999ae3fbc29873804 else 0) else (if j = 433 then 0x61ef4a84027f672d35af9823dc02aa6f001 else 0)) else (if j < 435 then (if j = 434 then 0x63ed3a74018ae69c69c197a48b92886dc3c else 0) else (if j = 435 then 0x61ec1ab0018825cc51d098a3eb227a7544d else 0))) else (if j < 438 then (if j < 437 then (if j = 436 then 0x6d2e69a4019e654c05d28ea5abeea96343e else 0) else (if j = 437 then 0x6c2f89880198e6dc39cc8b657c6eae6302b else 0)) else (if j < 439 then (if j = 438 then 0x6d6c698c01a265bb35f58b257bc68465c74 else 0) else (if j < 440 then (if j = 439 then 0x6bed19a4019c253bc9ea8de52bd29467455 else 0) else (if j = 440 then 0x733056c401c2281a96287e663d9eb556032 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 419 then (if j < 317 then (if j < 298 then (if j < 272 then (if j < 269 then (if j < 267 then (if j = 266 then 0x80001a4e7d87e993c942adac2776944f0d9 else 0) else (if j = 267 then 0x80001a72508a2a13656cae6b679a8d50cda else 0)) else (if j < 271 then (if j = 269 then 0x800019be478ba6351571abea377a7a55cff else 0) else (if j = 271 then 0x8000193e248e68a4d591aca9879e7a568fc else 0))) else (if j < 281 then (if j < 273 then (if j = 272 then 0x8037fd95667ca025d1d2ffdf944d558d968 else 0) else (if j = 273 then 0x8037eca9b7761828e992ffde247d5b90165 else 0)) else (if j < 290 then (if j = 281 then 0x803bbdc51581df76edc7ffdd94015693982 else 0) else (if j < 293 then (if j = 290 then 0x800019fa249fe5953934b0aa37427e544fc else 0) else (if j = 293 then 0x800017c60e814a29eae6aaa5f7dd2e6be29 else 0))))) else (if j < 305 then (if j < 301 then (if j < 299 then (if j = 298 then 0x80001776078e8e7952aea52568414568227 else 0) else (if j = 299 then 0x800017ba418102da4317aa2647ed1d6b238 else 0)) else (if j < 303 then (if j = 301 then 0x80001742357a0f28fae8a56637e9276e233 else 0) else (if j = 303 then 0x800018064c6a0e190aeca76657cd1f6ee35 else 0))) else (if j < 311 then (if j < 308 then (if j = 305 then 0x80001662278343cab753a766b7b11a6d245 else 0) else (if j = 308 then 0x80387bf5e56ce01aa8caffdd0465529616f else 0)) else (if j < 314 then (if j = 311 then 0x803bbda1b86f17fa2d22ffda44995a96585 else 0) else (if j < 316 then (if j = 314 then 0x80381dc9c766daa681e6ffd8a6d55286d56 else 0) else (if j = 316 then 0x8038de6191609ef46e4bffd8b7494b8314c else 0)))))) else (if j < 327 then (if j < 322 then (if j < 320 then (if j < 319 then (if j = 317 then 0x80388dd5886ed8453e78ffd936d94c8714f else 0) else (if j = 319 then 0x8038bd2ddd6b0e78363fffd896855a8b94f else 0)) else (if j < 321 then (if j = 320 then 0x8038ee41a8629843d6c8ffd827315187943 else 0) else (if j = 321 then 0x8039fea1845d5d4322c5ffd8578d4a83d3f else 0))) else (if j < 324 then (if j < 323 then (if j = 322 then 0x8039adfd776d1643e2fdffd8e7214b87940 else 0) else (if j = 323 then 0x8039ce018f68d5d50ab2ffd966e95485946 else 0)) else (if j < 325 then (if j = 324 then 0x80391d1d77770ed642efffd956a14f8b547 else 0) else (if j < 326 then (if j = 325 then 0x803a3e1dbc670e941b38ffd896f55b88d3b else 0) else (if j = 326 then 0x803b4e619d665552af38ffd8a7515486932 else 0))))) else (if j < 331 then (if j < 329 then (if j < 328 then (if j = 327 then 0x803acd4562784d85434bffd976c9508ad3b else 0) else (if j = 328 then 0x803a9d419d784796871fffd996715c8b142 else 0)) else (if j < 330 then (if j = 329 then 0x80398bb9e57d030d25caffd915f15b8fd5e else 0) else (if j = 330 then 0x8039ebdda482c1daaa9cffd8e6055a91554 else 0))) else (if j < 378 then (if j < 333 then (if j = 331 then 0x803bbdf18e6b4e94bb3affd9a6e55987536 else 0) else (if j = 333 then 0x80001735f78d049afb09a7a5b7f13b68237 else 0)) else (if j < 416 then (if j = 378 then 0x803ff540f58522abee7d64b096ddd2aad31 else 0) else (if j < 418 then (if j = 416 then 0x803b4ddd9c6acd23a790ffd8472d548ad30 else 0) else (if j = 418 then 0x803aed2db36b0867f6dbffd726b5598ed4d else 0))))))) else (if j < 551 then (if j < 503 then (if j < 444 then (if j < 421 then (if j < 420 then (if j = 419 then 0x803b2cb9617c45c78f4affd9167d558dd44 else 0) else (if j = 420 then 0x803e5e797f6c549466d6ffd59759568e541 else 0)) else (if j < 443 then (if j = 421 then 0x803ecde9a56d47c77ed9ffd506e95d93d4a else 0) else (if j = 443 then 0x800019294f82a8268634705927de7683e2f else 0))) else (if j < 446 then (if j < 445 then (if j = 444 then 0x8000194157962446edfe6c19582a6c85230 else 0) else (if j = 445 then 0x800019c15d8ca3d6063c6ed8480e6783648 else 0)) else (if j < 447 then (if j = 446 then 0x800018cd138e66179a37699a28066c86232 else 0) else (if j < 457 then (if j = 447 then 0x800018d1818524c75a116fda07f26986622 else 0) else (if j = 457 then 0x800018697392a376824d6e9938326483e34 else 0))))) else (if j < 531 then (if j < 505 then (if j < 504 then (if j = 503 then 0x800018c908772ab74e676e5a17b67584a31 else 0) else (if j = 504 then 0x800018614a7b6697fa476d9ae7ca6987a21 else 0)) else (if j < 506 then (if j = 505 then 0x800017993886a8178e616d9a97f6708521f else 0) else (if j = 506 then 0x8000185d717ee7a6127772d907e26e82a33 else 0))) else (if j < 537 then (if j < 532 then (if j = 531 then 0x8000165a3269e3889635669ff849dd8ca47 else 0) else (if j = 532 then 0x80001715df6ce537f25a6b605859d28ae3b else 0)) else (if j < 541 then (if j = 537 then 0x8000188e1b5c9e879e836363869a0d8de50 else 0) else (if j < 544 then (if j = 541 then 0x80001715c75f64382aac6522a6e5fb8da57 else 0) else (if j = 544 then 0x8000173d8d75667886476e1ec885d48f22c else 0)))))) else (if j < 746 then (if j < 705 then (if j < 692 then (if j < 658 then (if j = 551 then 0x800018f9c36c9de7e2776d21b8b1b88862a else 0) else (if j = 658 then 0x8000163d668b9e3cbdc6aba357b27670cfb else 0)) else (if j < 703 then (if j = 692 then 0x800018d56594d4aa0a448a94e92d929c239 else 0) else (if j = 703 then 0x80001c9c3fa1d659066c8313aa1d769be4e else 0))) else (if j < 742 then (if j < 741 then (if j = 705 then 0x80023e2801a05628428082d3ca4d7a98a4b else 0) else (if j = 741 then 0x800019493e63a6f4c343aa31552e4e5f131 else 0)) else (if j < 743 then (if j = 742 then 0x800019c90a42e63557bfad72752a4b5f514 else 0) else (if j < 745 then (if j = 743 then 0x800019f1726363557af0acf075423a6492e else 0) else (if j = 745 then 0x8007bed0019618c7a67d7f95fa318c93640 else 0))))) else (if j < 750 then (if j < 748 then (if j < 747 then (if j = 746 then 0x80084fc801869a074a807dd6aa558d9163b else 0) else (if j = 747 then 0x800c2fbc01879ad726797e97f9f99d8ea34 else 0)) else (if j < 749 then (if j = 748 then 0x800d8ffc287b1cb6a6777ed8ba1d9e8c626 else 0) else (if j = 749 then 0x800e9ffc71681ce6f2647cd9c9d9ac8b226 else 0))) else (if j < 753 then (if j < 751 then (if j = 750 then 0x80104ffcd747df17364d7c9b39c9b289216 else 0) else (if j = 751 then 0x800e7ffd0d42dfb6f6307c9b09f9ac88a15 else 0)) else (if j < 758 then (if j = 753 then 0x800018f1896965a666a3a86f258e4164d38 else 0) else (if j < 760 then (if j = 758 then 0x800019dd5456e2f5076aaa72250e4263127 else 0) else (if j = 760 then 0x800018d19c5465674ab7aa2fa59a4066522 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 229 oHint uHint (229+k)) 544 10 := by
  decide +kernel


theorem checked : Rows 229 230 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row229

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
