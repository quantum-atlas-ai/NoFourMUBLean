import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row064

private def oHint (j : Nat) : Nat := (if j < 160 then (if j < 152 then (if j < 142 then (if j < 129 then (if j = 128 then 0x56b5233a97f72bd29961006e37cade77e75 else 0) else (if j < 130 then (if j = 129 then 0x59f5d38a89f96e420551006ba88ef47266e else 0) else (if j = 130 then 0x4d73d3469ff42bc129c0006e46eebb85e96 else 0))) else (if j < 143 then (if j = 142 then 0x76497e0df6288a67778d78bff2d4e0aa9e9 else 0) else (if j < 151 then (if j = 143 then 0x6e086eedd2198a7803977c7ff270bdc3db1 else 0) else (if j = 151 then 0x7a491e2dc228484843aa7f3ff2e4d4b1dbb else 0)))) else (if j < 155 then (if j < 153 then (if j = 152 then 0x4d31f4c69bf06ae059b5006dc6e69385aca else 0) else (if j < 154 then (if j = 153 then 0x54b3a49a79f22d9051b3006c2806bb81685 else 0) else (if j = 154 then 0x52ee35f65ddf69e00612116bf70e768b69e else 0))) else (if j < 157 then (if j < 156 then (if j = 155 then 0x516cd6567dd668d0060f182a36ba568bed3 else 0) else (if j = 156 then 0x53a7d77a42bee53006982b69a62e25936c3 else 0)) else (if j < 158 then (if j = 157 then 0x51a9f69e4fcca720066b22eae63e4792aaf else 0) else (if j = 158 then 0x4c2df58e8cdb6890062212abe63a5b8f6db else 0))))) else (if j < 198 then (if j < 163 then (if j < 161 then (if j = 160 then 0x53b3a42262f66e4075c1006cc7f2e282655 else 0) else (if j < 162 then (if j = 161 then 0x516ab67a6ed16890062b1ee9c68e588e2be else 0) else (if j = 162 then 0x532bf6365dd1697006401dea26ce638fa9b else 0))) else (if j < 196 then (if j < 164 then (if j = 163 then 0x5068f6fe69c0e610067a2829360a2a932dd else 0) else (if j = 164 then 0x546857725bc0a65006682928867631902cd else 0)) else (if j < 197 then (if j = 196 then 0x7b0abd7a0735c7d8036f74bff345179f5d2 else 0) else (if j = 197 then 0x77c94d8df72d4d57377877fff2f4e8a5dee else 0)))) else (if j < 201 then (if j < 199 then (if j = 198 then 0x7f4a9d1226308c77276a743ff395089c1dc else 0) else (if j < 200 then (if j = 199 then 0x75490e01ee25cc07df70793ff2fce3b71a7 else 0) else (if j = 200 then 0x77c83e0dca204dd777a37fbff2e0b5b71c4 else 0))) else (if j < 205 then (if j < 204 then (if j = 201 then 0x76098e5a0b1d89c7eb8278bff310e2b79a5 else 0) else (if j = 204 then 0x70c83f11af188848f79c80fff2a0c0cd96b else 0)) else (if j < 206 then (if j = 205 then 0x7d8a8dbdff2cc748178f78bff35cfea71b8 else 0) else (if j = 206 then 0x834a4ce1ea3a0b77c7747b3ff398ffa05b8 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 428 then (if j < 393 then (if j < 310 then (if j < 279 then (if j < 273 then (if j < 251 then (if j = 241 then 0x803705593088dd5743af6ad4360a0661fff else 0) else (if j = 251 then 0x803ff0f71e82b725e9ab6bd7daefd2668a9 else 0)) else (if j < 275 then (if j = 273 then 0x800013de429b990eb51b63e358da16c38e3 else 0) else (if j < 276 then (if j = 275 then 0x800014aa2395217c51346662b8e61dbdcf0 else 0) else (if j = 276 then 0x8000144e189e9d3e84e6612238de1ac84e7 else 0)))) else (if j < 298 then (if j < 280 then (if j = 279 then 0x800015920397a63a95336761e90e23b7502 else 0) else (if j < 284 then (if j = 280 then 0x8000150e1298e2bc90f8642208ee1ac10f7 else 0) else (if j = 284 then 0x800015a1f897689a951666e158f628b9506 else 0))) else (if j < 308 then (if j = 298 then 0x800017154daae63925958c188949e457ab2 else 0) else (if j < 309 then (if j = 308 then 0x800112ee4698dc0ffcdc6262b89e17cc8de else 0) else (if j = 309 then 0x80001486358e229d150465a2a8b219c2cf0 else 0))))) else (if j < 380 then (if j < 333 then (if j < 312 then (if j = 310 then 0x800015422e8de4fc10f866a268be19be101 else 0) else (if j = 312 then 0x800015360597a5fc48df63a148d21dc2902 else 0)) else (if j < 356 then (if j = 333 then 0x800016bd54a6614ac1a08a189909ec586c0 else 0) else (if j < 379 then (if j = 356 then 0x800016ada595e47a1d8a82d9987e0864aa5 else 0) else (if j = 379 then 0x800019aa708c98c5321a8828f8bd6d725e9 else 0)))) else (if j < 383 then (if j < 381 then (if j = 380 then 0x800019c69f761d1541f78c69f899766bde3 else 0) else (if j < 382 then (if j = 381 then 0x80001a0ec188db1409e48b6a08a161725de else 0) else (if j = 382 then 0x800019d2a78cd9257dbf84e9e8cd74749d3 else 0))) else (if j < 390 then (if j = 383 then 0x800019cadf785ee49db88b2b3895706d9d1 else 0) else (if j < 391 then (if j = 390 then 0x800019025e6b6006661d8c6938a986671ed else 0) else (if j = 391 then 0x80001906aa8adbd4461a876a68b15f721e8 else 0)))))) else (if j < 409 then (if j < 403 then (if j < 395 then (if j < 394 then (if j = 393 then 0x800018ba7e71e1d526288e69b8a96f68df0 else 0) else (if j = 394 then 0x800019624a7b1d164e0f8a6868c1806c5ef else 0)) else (if j < 396 then (if j = 395 then 0x800018da5e98d934ea3a83e8a8e964765f0 else 0) else (if j < 397 then (if j = 396 then 0x800018ea83879a85f5fe83e9c8d17b719df else 0) else (if j = 397 then 0x8000190291692225760d8ce988897d651ff else 0)))) else (if j < 406 then (if j < 404 then (if j = 403 then 0x8000183a366e67f735af78e6187dde96565 else 0) else (if j < 405 then (if j = 404 then 0x800018d25d7066b6e5807ae61891e58ed6f else 0) else (if j = 405 then 0x8000188a5b7ba12689db7c67d8a1bf8c579 else 0))) else (if j < 407 then (if j = 406 then 0x800019467d806105b5ad802768bdbb86187 else 0) else (if j < 408 then (if j = 407 then 0x8000186e417f65f66da77ca5e8b9c991572 else 0) else (if j = 408 then 0x800018563381e1a62e0a7e27789dab91579 else 0))))) else (if j < 415 then (if j < 412 then (if j < 410 then (if j = 409 then 0x80001952226a63e795b67d264895e193154 else 0) else (if j < 411 then (if j = 410 then 0x800019c64e6c22b74d897ea618a5e88b166 else 0) else (if j = 411 then 0x80001996417c9e1669e9826798bdb78ad6c else 0))) else (if j < 413 then (if j = 412 then 0x800019022478de271e0e7ee7f8a5bc90160 else 0) else (if j < 414 then (if j = 413 then 0x800018e2448fdbd5a620826848e1988917f else 0) else (if j = 414 then 0x8000188e067ae477bdb17aa588c9e095556 else 0)))) else (if j < 425 then (if j < 423 then (if j = 415 then 0x8000191e1d7d650771757b2428cdec8e978 else 0) else (if j < 424 then (if j = 423 then 0x8034b77fff60a0d53d448075d82583858fe else 0) else (if j = 424 then 0x803466b3ff5962955572817668357c864f2 else 0))) else (if j < 426 then (if j = 425 then 0x8035678bff5be015dd377fb7b83578810fd else 0) else (if j < 427 then (if j = 426 then 0x80362753ff5d9fc5dd44827858297d84cd7 else 0) else (if j = 427 then 0x8035d7b7ff655fc53d3482b8082579854de else 0))))))) else (if j < 638 then (if j < 458 then (if j < 433 then (if j < 430 then (if j < 429 then (if j = 428 then 0x8035676bff5fe1149d7082f718217c8a4d5 else 0) else (if j = 429 then 0x8035c6e3ff5560b6455781f8d83978824dc else 0)) else (if j < 431 then (if j = 430 then 0x8035b75fff5da065ad428278e8317182ce0 else 0) else (if j < 432 then (if j = 431 then 0x8035e6cfff60216549678538e82d7287cc0 else 0) else (if j = 432 then 0x803797b7ff5d5d46a523837b182577804c1 else 0)))) else (if j < 437 then (if j < 434 then (if j = 433 then 0x8036776bff4e1f75e97f8339e82573870bd else 0) else (if j < 436 then (if j = 434 then 0x80372823ff571db5a95982faa8156e854c1 else 0) else (if j = 436 then 0x8037677fff65df04b96b8579d81d748b0a6 else 0))) else (if j < 438 then (if j = 437 then 0x8038a74fff655d161144863b881d7886497 else 0) else (if j < 439 then (if j = 438 then 0x803987dfff651bf5ad4b873d480d6a86887 else 0) else (if j = 439 then 0x8037d763ff579e857187863b98156c8a893 else 0))))) else (if j < 463 then (if j < 460 then (if j < 459 then (if j = 458 then 0x80001a361a885c2885549a60c92170865ba else 0) else (if j = 459 then 0x8000199a469a1648956495dfc9657a835cd else 0)) else (if j < 461 then (if j = 460 then 0x800018c2209b16292597931e799d88841ce else 0) else (if j < 462 then (if j = 461 then 0x800019a204a1d689255c969dd99576841dd else 0) else (if j = 462 then 0x8000197e45835a2809aa9761293d8782db0 else 0)))) else (if j < 631 then (if j < 508 then (if j = 463 then 0x800019723d9f12b871a5965df99988809d6 else 0) else (if j < 630 then (if j = 508 then 0x800019a62096d5890d81975ea96d82851c8 else 0) else (if j = 630 then 0x800019c94056a3d82ab3a094154a568ca62 else 0))) else (if j < 636 then (if j = 631 then 0x80001ad9283c6789a256a2d2a53a6b8ba63 else 0) else (if j < 637 then (if j = 636 then 0x8000158a954c29885a2e5628b5fa8a95dbe else 0) else (if j = 637 then 0x8000164a6e5fe4e89a125be7d64675929c4 else 0)))))) else (if j < 712 then (if j < 643 then (if j < 640 then (if j < 639 then (if j = 638 then 0x800015e6cc376cb945c85129c5927a9cdcf else 0) else (if j = 639 then 0x80001502ba312ec956024f29c586899e1c6 else 0)) else (if j < 641 then (if j = 640 then 0x80001652894aa6a9e5dd552905ea6c995d3 else 0) else (if j < 642 then (if j = 641 then 0x8000150a6651e8592e445668c60286971b9 else 0) else (if j = 642 then 0x800015e666522598766656e8265689919be else 0)))) else (if j < 707 then (if j < 645 then (if j = 643 then 0x8000160a4061e349223f5b67c65e7391dc5 else 0) else (if j < 658 then (if j = 645 then 0x8000167e9e42a7c89e1c53a8560e80959d4 else 0) else (if j = 658 then 0x803a6535e56050bffe3d9365d3e0b9c728c else 0))) else (if j < 709 then (if j = 707 then 0x800015067c5e66a802625a28962e8b91db2 else 0) else (if j < 711 then (if j = 709 then 0x8000149e5060a508929559a8864e8b911af else 0) else (if j = 711 then 0x803ffd1552502414e6b364b44715499c1b0 else 0))))) else (if j < 770 then (if j < 765 then (if j < 763 then (if j = 712 then 0x803ffaa91c71e435b6c667f476a15299dba else 0) else (if j < 764 then (if j = 763 then 0x803efffddd11259446785c7287a9639bdb0 else 0) else (if j = 764 then 0x80364fae28006394ee7a626d67cd9e971b9 else 0))) else (if j < 768 then (if j = 765 then 0x80337fea2d006544ee4a642af80da9971bd else 0) else (if j < 769 then (if j = 768 then 0x803ffce99743639562935f33674d62991b9 else 0) else (if j = 769 then 0x803fff199f24a1149ad65f3457355d9f19e else 0)))) else (if j < 775 then (if j < 771 then (if j = 770 then 0x803ffca583485f1586e55eb486e16f9c5ab else 0) else (if j < 772 then (if j = 771 then 0x803ffbc9775de1157eb36472d71953a29a2 else 0) else (if j = 772 then 0x803ffee5bf1e61356ea25cf247c961a4d87 else 0))) else (if j < 776 then (if j = 775 then 0x803ffe29ae4462f3f28f61f2475945a35b2 else 0) else (if j < 777 then (if j = 776 then 0x803ffe81e3271ec4c2cb57f2e74575a01b2 else 0) else (if j = 777 then 0x803fff62021c23142e7c527157a5769d9d2 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 64 oHint uHint (64+k)) 704 15 := by
  decide +kernel


theorem checked : Rows 64 65 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row064

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
