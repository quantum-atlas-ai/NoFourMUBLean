import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row265

private def oHint (j : Nat) : Nat := (if j < 431 then (if j < 426 then (if j < 424 then (if j = 423 then 0x55755b3c7358280ffcf191104c9acda5430 else 0) else (if j < 425 then (if j = 424 then 0x4fb3ebb87652a4bffd1699100c06baad42c else 0) else (if j = 425 then 0x49b3abfc6951a58ffd0da08f6be297b1833 else 0))) else (if j < 429 then (if j < 427 then (if j = 426 then 0x59f65b38016669cfb1237c132daef09c811 else 0) else (if j = 427 then 0x6072bae40178e83e81507bd7bcbad090c56 else 0)) else (if j < 430 then (if j = 429 then 0x4cb4fc28195626bffd2d8e90bcdac5ae008 else 0) else (if j = 430 then 0x53323bd80169e5ef1d4e8c952c26afa1c3d else 0)))) else (if j < 435 then (if j < 433 then (if j < 432 then (if j = 431 then 0x63713adc017e261e057978595c62d38f463 else 0) else (if j = 432 then 0x60f21ad00176a9add5747297dd22c192866 else 0)) else (if j < 434 then (if j = 433 then 0x64b1ca98017768bded8371188d2ad68d85e else 0) else (if j = 434 then 0x686f9a480183e8cd099c701b1ca6ba86c91 else 0))) else (if j < 438 then (if j < 437 then (if j = 435 then 0x662e9a9c0182e7accdad731b2c3ea88b49d else 0) else (if j = 437 then 0x7171d98c018e2a0ce198625bad7ee07d888 else 0)) else (if j < 439 then (if j = 438 then 0x74ee9954019be90ba1cc635ecca2be774c4 else 0) else (if j = 439 then 0x726f49900195a7fc45be65ddecaacf7b4a6 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 454 then (if j < 363 then (if j < 351 then (if j < 307 then (if j < 285 then (if j < 267 then (if j = 266 then 0x80001972608fe8d4555f862639a6ae5451d else 0) else (if j = 267 then 0x8000197a5a916894316c87e599aead56118 else 0)) else (if j < 291 then (if j = 285 then 0x803ffed96d8438e3ac5ff3de07796e74530 else 0) else (if j = 291 then 0x803fff115f73f764947cfb9c57717376920 else 0))) else (if j < 349 then (if j < 348 then (if j = 307 then 0x802955e6279b89affd58279f986f10949ed else 0) else (if j = 348 then 0x8028b5e23b96c98ffd5a341e3862e194e03 else 0)) else (if j < 350 then (if j = 349 then 0x802b95c638944aaffd5c361d985ed399a01 else 0) else (if j = 350 then 0x802d95b63d94cd4ffd2d1fdde90f159ade2 else 0)))) else (if j < 357 then (if j < 355 then (if j < 353 then (if j = 351 then 0x803355d2348e8c2ffd5a145eb93737a25b6 else 0) else (if j = 353 then 0x803e4515f890851fd639006438bb8aae14b else 0)) else (if j < 356 then (if j = 355 then 0x8038b502058e480ffe01212207fb0daed97 else 0) else (if j = 356 then 0x803ff5a5ff8681cf1e990ce5d8235bb493b else 0))) else (if j < 359 then (if j < 358 then (if j = 357 then 0x803d75522184c3effe3a1a2337df28b8165 else 0) else (if j = 358 then 0x803d6552168a41bffe531ba2983b3aafd62 else 0)) else (if j < 360 then (if j = 359 then 0x803ff4cdda8c044f0abc11a6581f46b4936 else 0) else (if j = 360 then 0x803ff6d19d8458bcc1dc216618be6cbb192 else 0))))) else (if j < 443 then (if j < 374 then (if j < 372 then (if j < 366 then (if j = 363 then 0x803ff5ad9b861cbce5d7212608aa5dbd1a1 else 0) else (if j = 366 then 0x803ff6c58085598c91f920a6c8e65db9198 else 0)) else (if j < 373 then (if j = 372 then 0x803ff5a5f67c46ed8add17a7d81f32b4d19 else 0) else (if j = 373 then 0x803ff4c20f7fc72fa66311e587db26c0942 else 0))) else (if j < 378 then (if j < 375 then (if j = 374 then 0x803ff576018243de02dc1ce6981b3fb1d16 else 0) else (if j = 375 then 0x803ff60a2e74c46df2b91be657f72bb9d1c else 0)) else (if j < 441 then (if j = 378 then 0x803ff6ad2682ddbc4e313fa9d84212b1d7b else 0) else (if j = 441 then 0x803f85020c8643effe5d10e4080b32bc957 else 0)))) else (if j < 449 then (if j < 445 then (if j < 444 then (if j = 443 then 0x800018dd2e8e264712364f973922ca81e33 else 0) else (if j = 444 then 0x800018f93b8e65f706284c17a956c283a30 else 0)) else (if j < 446 then (if j = 445 then 0x80001925408fe5568e394fd73916c281a3f else 0) else (if j = 446 then 0x8000189d248d279746324858495ebf83a36 else 0))) else (if j < 451 then (if j < 450 then (if j = 449 then 0x803ff53a3a6dca3ebe6a13a647eb0dc9121 else 0) else (if j = 450 then 0x803ff5963379043f566b17a4280321bfd40 else 0)) else (if j < 452 then (if j = 451 then 0x803ff49e1c7a499f825814a527e312c613b else 0) else (if j < 453 then (if j = 452 then 0x803ff5ba1d7207fe3a9d16e6682713be529 else 0) else (if j = 453 then 0x803ff4fe18738a6dc2c21e2798030abd110 else 0))))))) else (if j < 646 then (if j < 556 then (if j < 503 then (if j < 457 then (if j < 455 then (if j = 454 then 0x803ff5aa4a7045ee3a9d1ea5c7d318c0d19 else 0) else (if j = 455 then 0x803ff54a466dc8dece6f182547e70cc9122 else 0)) else (if j < 461 then (if j = 457 then 0x800018d5468ce5a6de3c4e979956bb81e33 else 0) else (if j = 461 then 0x80377731e7e8d2890d4362987ffdb666d9f else 0))) else (if j < 505 then (if j < 504 then (if j = 503 then 0x80001889188b2827563e4c17d932c681a38 else 0) else (if j = 504 then 0x8000183d3b89e7378e344c58c932b984a2a else 0)) else (if j < 506 then (if j = 505 then 0x800018592989e787863d4b980972be8222d else 0) else (if j = 506 then 0x800018bd3a8c6606ee465357191ec080237 else 0)))) else (if j < 579 then (if j < 576 then (if j < 575 then (if j = 556 then 0x8000172e1354a3b82a8a472557126385a50 else 0) else (if j = 575 then 0x80001631d4a3643bb4e56a9a4a02c19192d else 0)) else (if j < 577 then (if j = 576 then 0x800015c1e4a4615d30bb61193a5ad793d2f else 0) else (if j = 577 then 0x80001605f4a2e27c40c966190a22ce90d42 else 0))) else (if j < 582 then (if j < 581 then (if j = 579 then 0x800015c2019be0cd04d362999a26cd8ed4e else 0) else (if j = 581 then 0x80001605f3a79eddf8835bd87a5aea92942 else 0)) else (if j < 583 then (if j = 582 then 0x800016a5f2a362fbf4ab6699a9eed68dd47 else 0) else (if j = 583 then 0x800015fe109fde2dc89f5b98ea2ae78e55d else 0))))) else (if j < 655 then (if j < 650 then (if j < 648 then (if j < 647 then (if j = 646 then 0x800015f1bead65ec709965988a62df9491c else 0) else (if j = 647 then 0x8000152df2a8607de0a45cd76a96e594d3d else 0)) else (if j < 649 then (if j = 648 then 0x80001526139fa00db4ba5d57ba6ade9015b else 0) else (if j = 649 then 0x8000150a09a9196fec7f5096da9eff93161 else 0))) else (if j < 653 then (if j < 651 then (if j = 650 then 0x800015bde4ab637d287f5e57aa76ef92939 else 0) else (if j = 651 then 0x8000164ddaa425ec249d65996a32dd8ed32 else 0)) else (if j < 654 then (if j = 653 then 0x8000160615a0a03d0ca25a58ba2af38c95f else 0) else (if j = 654 then 0x80001591e8a8df6ec8695617fa8aff91545 else 0)))) else (if j < 742 then (if j < 657 then (if j < 656 then (if j = 655 then 0x8004555e1ca3d53ffcaa4d182a1ef88f192 else 0) else (if j = 656 then 0x8000151e1ba2dacf48944a581a631a8dd70 else 0)) else (if j < 719 then (if j = 657 then 0x800545aa07ac957ffc8447d85a0f0f8f98f else 0) else (if j = 719 then 0x8039e80f0a6ca0b539e9006f29f2e769e03 else 0))) else (if j < 766 then (if j < 744 then (if j = 742 then 0x800019313250a6258b7a5f635872cb715a3 else 0) else (if j = 744 then 0x80001919645125556f636563b806c1731a2 else 0)) else (if j < 778 then (if j = 766 then 0x8036b6f5255b614673ff4615c95a1972353 else 0) else (if j < 780 then (if j = 778 then 0x803776a54156618697ff4856a935fe7275f else 0) else (if j = 780 then 0x803845fd365ee2a697ff47d728e1f871f76 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 265 oHint uHint (265+k)) 512 6 := by
  decide +kernel


theorem checked : Rows 265 266 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row265

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
