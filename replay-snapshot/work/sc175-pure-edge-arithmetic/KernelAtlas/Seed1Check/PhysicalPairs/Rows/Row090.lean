import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row090

private def oHint (j : Nat) : Nat := (if j < 637 then (if j < 391 then (if j < 382 then (if j < 380 then (if j = 379 then 0x574a3335a2ffe1623ee11f7d66eae72f626 else 0) else (if j < 381 then (if j = 380 then 0x53caa359cbffe1726ea41ffc86aeff35a12 else 0) else (if j = 381 then 0x5ac9e3c1e1ffe370b6bd1ebf7696cb39212 else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x6249234debf71dd252ea24bff6d6aa2ea30 else 0) else (if j = 383 then 0x5889d3760bffe171aa8e21be266eed39a04 else 0)) else (if j < 390 then (if j = 389 then 0x510d02d996ffe023bebd27f7972b312f209 else 0) else (if j = 390 then 0x51cb12c5acffdfa3eaa927f8f70f382edf4 else 0)))) else (if j < 395 then (if j < 393 then (if j < 392 then (if j = 391 then 0x534cc32ddfffe3022a95267946d71e389f7 else 0) else (if j = 392 then 0x518de28db3ffe2637aa22ef5075354339d9 else 0)) else (if j < 394 then (if j = 393 then 0x508d135db6ffe4e2a2772976971b4f3b5ca else 0) else (if j = 394 then 0x58c832e985ffe072e6f71f3e773ef726e12 else 0))) else (if j < 397 then (if j < 396 then (if j = 395 then 0x5acab2eda5ffe24206f2263bb736fc2da05 else 0) else (if j = 396 then 0x5809f265d8ffdd038ad725bc46f70728219 else 0)) else (if j < 636 then (if j = 397 then 0x4f0752fa1bffa301f275193ff683422cde0 else 0) else (if j = 636 then 0x54ec5cf66b68443a61f674ec800641946b2 else 0))))) else (if j < 644 then (if j < 640 then (if j < 638 then (if j = 637 then 0x4fea3c826e77401a122c6d6bc026518eada else 0) else (if j < 639 then (if j = 638 then 0x626fade27654c9cba5568a6a20060aa4677 else 0) else (if j = 639 then 0x592e0d6a885548eacda17a6c30062c9a29c else 0))) else (if j < 642 then (if j < 641 then (if j = 640 then 0x53abcd168a6b414b01ce752a700643956c8 else 0) else (if j = 641 then 0x4a699c3a7574c0399a5964ecd006618aef3 else 0)) else (if j < 643 then (if j = 642 then 0x4da95bf26e7880199e66692be06a5f8a2df else 0) else (if j = 643 then 0x4c66cb4a708180191a87636a90fa63856f7 else 0)))) else (if j < 707 then (if j < 651 then (if j < 645 then (if j = 644 then 0x4f264b0672850018fe926529c16e61842e8 else 0) else (if j = 645 then 0x5a6dbd32756284ab09c67fead0063498e99 else 0)) else (if j < 654 then (if j = 651 then 0x3f53b3a9b6dee5743a821b94ba25bb7e3ff else 0) else (if j = 654 then 0x40d362e9dae165756a391f52aa19b285fff else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x5029cc464c784019de616d6c40325691ec1 else 0) else (if j = 708 then 0x5224aa9263884018feac6728f1d65d86ad1 else 0)) else (if j < 710 then (if j = 709 then 0x4d667b024c834018feba646b20fe63892dd else 0) else (if j = 710 then 0x45e39822928f40166f9d572ce13e747ab16 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 227 then (if j < 163 then (if j < 146 then (if j < 140 then (if j < 127 then (if j = 118 then 0x803ff4eb7419e00826cd426e316e89b6a35 else 0) else (if j = 127 then 0x803ff3af89152a68d6484a6ba19672b8a42 else 0)) else (if j < 142 then (if j = 140 then 0x8000185e5a8bdad9815188a0167a318d9d6 else 0) else (if j < 143 then (if j = 142 then 0x80001716409d5657a6337f21ca19536e25f else 0) else (if j = 143 then 0x8000163a28929688de627ce1da5d416b26f else 0)))) else (if j < 157 then (if j < 151 then (if j = 146 then 0x80001826489419c8999c88e116d62d85dd2 else 0) else (if j = 151 then 0x800017720c971698464280a15a29576b260 else 0)) else (if j < 158 then (if j = 157 then 0x8000165e2f4ba05876ed5ea2253a38ba9f5 else 0) else (if j < 162 then (if j = 158 then 0x8000155e315d22c8fa9e5f6214f64bb71fe else 0) else (if j = 162 then 0x800015b24a5ce14852b35fa2550a3db7601 else 0))))) else (if j < 200 then (if j < 196 then (if j < 168 then (if j = 163 then 0x800015ee125d226822d56222151a39b69fd else 0) else (if j = 168 then 0x80001916d7261f97d6567421145a32aba24 else 0)) else (if j < 197 then (if j = 196 then 0x800016826ba19258d20e7d21da85426f259 else 0) else (if j < 199 then (if j = 197 then 0x8000159639a4d9c8760f7b618a6d3b72e62 else 0) else (if j = 199 then 0x800014de3997d7fa162c79e1eac1286fe69 else 0)))) else (if j < 205 then (if j < 201 then (if j = 200 then 0x800015e9fe989b88f2337ca17a593f6f66a else 0) else (if j < 204 then (if j = 201 then 0x8000169e6388d3b98e347de29a45446c25d else 0) else (if j = 204 then 0x800015e60f8795fa6e667c61caa53668e72 else 0))) else (if j < 221 then (if j = 205 then 0x8000177a58935288c62080a23a2d546b654 else 0) else (if j < 222 then (if j = 221 then 0x80001946aa5820d8657b7d9884ba36c6600 else 0) else (if j = 222 then 0x800019a6ba486348c1527b58d4a63fc9df3 else 0)))))) else (if j < 549 then (if j < 259 then (if j < 247 then (if j < 243 then (if j = 227 then 0x80001b86c15f57f8913a8799f48e28c75da else 0) else (if j = 243 then 0x8000198ab1449ed75e117021e4e227a5e27 else 0)) else (if j < 249 then (if j = 247 then 0x80001a3aa73662c6921b71a154da2da7a20 else 0) else (if j < 254 then (if j = 249 then 0x800019eef82f1e66c6327521d4621fa8a32 else 0) else (if j = 254 then 0x80001aa61f3a21f792446ce2151e36a6610 else 0)))) else (if j < 520 then (if j < 264 then (if j = 259 then 0x80001b5e663921b5e643712474f623a0211 else 0) else (if j < 292 then (if j = 264 then 0x80001bae6339a0654e6a73e6d4a61b9f1ff else 0) else (if j = 292 then 0x803ffced967ca51a206629e637967360f15 else 0))) else (if j < 524 then (if j = 520 then 0x8030c3f3ff82d999511986ee48dda96b982 else 0) else (if j < 547 then (if j = 524 then 0x803373dfff8f5d284cf286f0a9058b6a970 else 0) else (if j = 547 then 0x803ffe51dd87cc45ae3f3c1de7b701ac98e else 0))))) else (if j < 588 then (if j < 551 then (if j < 550 then (if j = 549 then 0x803ffcf9cf964e86aa06421dd732feb6d72 else 0) else (if j = 550 then 0x803ffd41c18b08977a5a3eddb7531cac587 else 0)) else (if j < 569 then (if j = 551 then 0x803fff25cf8cc3b63e6838dd47b31aa75a1 else 0) else (if j < 574 then (if j = 569 then 0x800016370597943909854e9557fdf79ab06 else 0) else (if j = 574 then 0x80001607039c191805734c97d831fa8fb03 else 0)))) else (if j < 682 then (if j < 678 then (if j = 588 then 0x800017661b55f16cb0718fdbe5aee59dd3f else 0) else (if j < 681 then (if j = 678 then 0x803857db40005ecd91768e4e86e170fe5cc else 0) else (if j = 681 then 0x803734fb0b3dda5e1d8d8b0e86ad92ffdbb else 0))) else (if j < 685 then (if j = 682 then 0x8037e31b0656982e65b5884ef699a7ffdae else 0) else (if j < 714 then (if j = 685 then 0x8037b432d45057ee45c7874ef699a2ffdb7 else 0) else (if j = 714 then 0x8038ec56110560bc9d978a8f66a965ffdde else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 90 oHint uHint (90+k)) 688 5 := by
  decide +kernel


theorem checked : Rows 90 91 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row090

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
