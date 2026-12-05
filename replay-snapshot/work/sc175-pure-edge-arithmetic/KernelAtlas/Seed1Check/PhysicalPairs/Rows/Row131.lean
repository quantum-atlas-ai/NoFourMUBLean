import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row131

private def oHint (j : Nat) : Nat := (if j < 673 then (if j < 430 then (if j < 426 then (if j < 424 then (if j = 423 then 0xbfcdc9ebff656c219cc08aa44667a62a1a1 else 0) else (if j < 425 then (if j = 424 then 0xbfcdd96fff64ec7154ef88a55637bc2a58e else 0) else (if j = 425 then 0xc18fe9cbff5fab4250c28521e703b5271b4 else 0))) else (if j < 427 then (if j = 426 then 0xc350499bff5aace248cb80e71673a72a997 else 0) else (if j < 428 then (if j = 427 then 0xc450f9b7ff5e6e01b0c97da426bbb730999 else 0) else (if j = 428 then 0xc54ef9a3ff646e90b8ec8566d62fb430974 else 0)))) else (if j < 445 then (if j < 443 then (if j = 430 then 0xc391d973ff5b2d0210dd7c2356efc22dd9e else 0) else (if j < 444 then (if j = 443 then 0xc6d83ffe0668e765fc5882163927bd768ba else 0) else (if j = 444 then 0xc397fffe206ae705a84e83d708f39a764d8 else 0))) else (if j < 447 then (if j = 445 then 0xc5184ffe1768e55588848656e91b99794bb else 0) else (if j < 672 then (if j = 447 then 0xc6997ffe1865e736184d80d6a94fa5754ca else 0) else (if j = 672 then 0x52f56ffd21331afc9548e5d6b35daad2930 else 0))))) else (if j < 680 then (if j < 677 then (if j < 675 then (if j = 673 then 0x4d749fd8f23f1a2ce14dffd7824188c495a else 0) else (if j < 676 then (if j = 675 then 0x4ab44ffd013ddafc993dec5862ad83d1153 else 0) else (if j = 676 then 0x4ff5affd3e27dbdccd3ae25952c9c5d5d11 else 0))) else (if j < 678 then (if j = 677 then 0x4fb4bffd262b1b9cdd4af6d9a221bcc552d else 0) else (if j < 679 then (if j = 678 then 0x52f15ffcc63f5d0c1d72f49bc25d93b8162 else 0) else (if j = 679 then 0x50b24ffcef34dcfc5565e9db42ad98c514a else 0)))) else (if j < 684 then (if j < 681 then (if j = 680 then 0x5630fffd072b1e3bfd75e8dd6281c0b7943 else 0) else (if j < 682 then (if j = 681 then 0x47b3cffd04369bdce938fe1b716197c414d else 0) else (if j = 682 then 0x47748ffd2132dbfcd12ae8db02199dd4d34 else 0))) else (if j < 714 then (if j < 685 then (if j = 684 then 0x5badcffcd236205b2594da9f2331b0ae568 else 0) else (if j = 685 then 0x4d72affd10281daca954e75d5229aec8d2d else 0)) else (if j < 716 then (if j = 714 then 0x5debaffcd933e24a9d98d3e0535db5a797b else 0) else (if j = 716 then 0x4d700ffcf82c1f1c4162e71ef205a7bfd4a else 0))))))

private def uHint (j : Nat) : Nat := (if j < 476 then (if j < 328 then (if j < 241 then (if j < 190 then (if j < 137 then (if j < 134 then (if j = 133 then 0x803ff582cf6cd55a323fdad5d575a6536e3 else 0) else (if j = 134 then 0x803ff69b2086954845b7d813d525c057af4 else 0)) else (if j < 138 then (if j = 137 then 0x803ff4badb825869a9fdd89784a9b1556f2 else 0) else (if j < 146 then (if j = 138 then 0x803ff5475299d4b811a1dc1484a1c159ef1 else 0) else (if j = 146 then 0x803ffbd17b845227c6747bb07509f097d77 else 0)))) else (if j < 222 then (if j < 193 then (if j = 190 then 0x803ff59f60811289bd9bd65414f1c156b09 else 0) else (if j < 194 then (if j = 193 then 0x803ff3db2e87964a35cbdf16947db058ee4 else 0) else (if j = 194 then 0x803ff56b4071977ae170d9d42509a75a700 else 0))) else (if j < 223 then (if j = 222 then 0x80001856444128fa75798a60863a3d975a9 else 0) else (if j < 238 then (if j = 223 then 0x80001902333ce5faad93891f9696309b5a2 else 0) else (if j = 238 then 0x80001a1afe7a145651bb5f68ebad6191d61 else 0))))) else (if j < 321 then (if j < 317 then (if j < 313 then (if j = 241 then 0x800017e68f5cdda8ddf16c26cafd7893d61 else 0) else (if j < 316 then (if j = 313 then 0x8006c60a9781305b74014f1e9bb1f892da9 else 0) else (if j = 316 then 0x800016ee2c89f4b62116435cfcd9f691db5 else 0))) else (if j < 318 then (if j = 317 then 0x800016762e927085bd6e3ede0d11da93dbd else 0) else (if j < 320 then (if j = 318 then 0x8000157e6490eb58e9083d1f2cf1cd971b6 else 0) else (if j = 320 then 0x80001672338d2e14a5ed3d5efcede0925bf else 0)))) else (if j < 324 then (if j < 322 then (if j = 321 then 0x80001715fb8f30a3c9ff3e1d4d0ded901cb else 0) else (if j < 323 then (if j = 322 then 0x80001675fd996b637269395e4d51d0929d1 else 0) else (if j = 323 then 0x800017320d8f2ab541ea401dacd5dc929d0 else 0))) else (if j < 325 then (if j = 324 then 0x800015da0e9a65b5266b3a1eed35bf959cd else 0) else (if j < 327 then (if j = 325 then 0x800016e22392e283f2b238df1cfdd0931d7 else 0) else (if j = 327 then 0x80001605e5a1a0b3c715329eed81b5955e5 else 0)))))) else (if j < 370 then (if j < 364 then (if j < 361 then (if j < 331 then (if j = 328 then 0x800016860d9c1c2506dd369ebd31bc961e0 else 0) else (if j < 360 then (if j = 331 then 0x8000171df295a0041ae8365e7d11c893dec else 0) else (if j = 360 then 0x80001615b88d9db99e4a55567882379c67d else 0))) else (if j < 362 then (if j = 361 then 0x80001749638d1b998e7b5117186e319ee86 else 0) else (if j < 363 then (if j = 362 then 0x800016054f972199666058968802369de8a else 0) else (if j = 363 then 0x800014799b92e2f9fa4d5855582e3b9ea89 else 0)))) else (if j < 367 then (if j < 365 then (if j = 364 then 0x800017091e972108b6895a1757ca329b694 else 0) else (if j < 366 then (if j = 365 then 0x800016256a8ee188ee8059162812369b694 else 0) else (if j = 366 then 0x8000161d788b5e6a22655016187e36a2a81 else 0))) else (if j < 368 then (if j = 367 then 0x80001725468aa158f67558d747de389d288 else 0) else (if j < 369 then (if j = 368 then 0x80001569518da129fa8e5155185a34a2697 else 0) else (if j = 369 then 0x800016e51089e12942af5356480a31a029e else 0))))) else (if j < 416 then (if j < 377 then (if j < 371 then (if j = 370 then 0x800016f8ad9864d89ec25a57076e319d6a8 else 0) else (if j < 376 then (if j = 371 then 0x8000157ce2a026b906945d15d78a369d6a2 else 0) else (if j = 376 then 0x800015a5529125a912635e56b782439c28a else 0))) else (if j < 378 then (if j = 377 then 0x800016b1219125782690601747523f99e95 else 0) else (if j < 397 then (if j = 378 then 0x8000152d2b90a5196e9c5ad7474a4a9e68d else 0) else (if j = 397 then 0x803b08e1da325c9ffd5e6544dd01abd8dce else 0)))) else (if j < 471 then (if j < 417 then (if j = 416 then 0x80001632079d1ed313472fa01d59bd945e6 else 0) else (if j < 419 then (if j = 417 then 0x800015da21a55643f7732de02d79af975e3 else 0) else (if j = 419 then 0x800015c5e0a09855b73a34e01d05ae981e1 else 0))) else (if j < 473 then (if j = 471 then 0x803954fa2871d685b3ff7e4f28f952757b1 else 0) else (if j < 475 then (if j = 473 then 0x803c14a9f37059264fff751149252d71bdf else 0) else (if j = 475 then 0x803af4161676d68693ff7c5098d53e737c9 else 0))))))) else (if j < 564 then (if j < 532 then (if j < 502 then (if j < 498 then (if j < 492 then (if j = 476 then 0x803bb525f87915462fff7710d8dd4773fcc else 0) else (if j < 497 then (if j = 492 then 0x800016f631bdd5c6b21781955d094964686 else 0) else (if j = 497 then 0x800015ca4dbd5886a21f83d6dcb53f64a82 else 0))) else (if j < 500 then (if j = 498 then 0x80001651c6bf17b8920f8195ccc53a6a286 else 0) else (if j < 501 then (if j = 500 then 0x80001551fdc25b770e2f8395eced3067a87 else 0) else (if j = 501 then 0x80001505fcc358b82a2483d71c8d3368685 else 0)))) else (if j < 522 then (if j < 510 then (if j = 502 then 0x800015b9faba17379a5a81d6ec693c66e94 else 0) else (if j < 520 then (if j = 510 then 0x803ff6a14b5c590b93331eddcc5db573f16 else 0) else (if j = 520 then 0x800281d7ff952009c0d14e32f8363172d8d else 0))) else (if j < 524 then (if j = 522 then 0x8000134baa9662594cba4bb1c86e3274d95 else 0) else (if j < 531 then (if j = 524 then 0x80001263b8a0a378acd14bf3386a387018a else 0) else (if j = 531 then 0x80001463e2821f3900d1b752399642631c3 else 0))))) else (if j < 539 then (if j < 535 then (if j < 533 then (if j = 532 then 0x800014d34988e2b84528b25289823e665d0 else 0) else (if j < 534 then (if j = 533 then 0x800013ff777f20d94135ad53a99e40691be else 0) else (if j = 534 then 0x8000151f957e1d78fd1bb492498e37669cd else 0))) else (if j < 537 then (if j = 535 then 0x800015d797939c37a4febf90f9762b601e3 else 0) else (if j < 538 then (if j = 537 then 0x80001dad1d875db56a25cb8f19362655a1a else 0) else (if j = 538 then 0x80001c51207fa215be3ebad0793e2e5a22a else 0)))) else (if j < 542 then (if j < 540 then (if j = 539 then 0x80001cc10c8c61859a15c050695a2c5761a else 0) else (if j < 541 then (if j = 540 then 0x80001c714e8da0752e0ebed019622a5ae19 else 0) else (if j = 541 then 0x80001b98f28523d6663fb1d1a966305a22f else 0))) else (if j < 546 then (if j = 542 then 0x80001afd378a64d5d61fadd1697e385de25 else 0) else (if j < 563 then (if j = 546 then 0x800015ef6187611874ddb511d98e3d639d8 else 0) else (if j = 563 then 0x80001bc10f73e3b72a2f6e24394e565a5f5 else 0)))))) else (if j < 743 then (if j < 574 then (if j < 569 then (if j < 565 then (if j = 564 then 0x80001bc55a5ba4769e5b6a23b95e665b1f5 else 0) else (if j < 568 then (if j = 565 then 0x80001bdd717762c695ed69e5e91a555f5e6 else 0) else (if j = 568 then 0x80001b05b887e0d6d1a96627b8f242661db else 0))) else (if j < 570 then (if j = 569 then 0x80001c1d8c7e5d66d5ea6aa7490642605e1 else 0) else (if j < 571 then (if j = 570 then 0x80001b75307126761a456de349526a5aded else 0) else (if j = 571 then 0x80001b21598aa296d5d96c2629164860de1 else 0)))) else (if j < 712 then (if j < 670 then (if j = 574 then 0x80001c41c772dff58dfd6a6828b2615fdcd else 0) else (if j < 671 then (if j = 670 then 0x8039dcda4d7c9fd2b1e0ffcf57a5ea4ca04 else 0) else (if j = 671 then 0x803ccc425c5fab22b9b4ffcd7879dc47a0c else 0))) else (if j < 741 then (if j = 712 then 0x8000154981bc9deb05a4669eda458dac5b1 else 0) else (if j < 742 then (if j = 741 then 0x803c88116fbf7932795f1489dfff2b859d2 else 0) else (if j = 742 then 0x803e08452db2f9c2a5b012896fff5680dc8 else 0))))) else (if j < 759 then (if j < 754 then (if j < 744 then (if j = 743 then 0x803b187981bef7f39103128b3fff1a849da else 0) else (if j < 753 then (if j = 744 then 0x803cc8d54bb5b93105d41409cfff36859c6 else 0) else (if j = 753 then 0x803d3725d4bf3995946b118a8fff3780ddd else 0))) else (if j < 756 then (if j = 754 then 0x803cb58e0dbc7805ccaf17497fff3a819d3 else 0) else (if j < 758 then (if j = 756 then 0x803d65ddf3b1f8f509011748bfff597f9c6 else 0) else (if j = 758 then 0x803af7fd6db7367299aa17c9bfff26855cb else 0)))) else (if j < 768 then (if j < 760 then (if j = 759 then 0x803bd765bdb8b783753414ca2fff41835c0 else 0) else (if j < 762 then (if j = 760 then 0x803f2621fdb1ba77184c11499fff677b5d5 else 0) else (if j = 762 then 0x803df58231b77767804110cb1fff5d7d1c3 else 0))) else (if j < 773 then (if j = 768 then 0x8000167e1f9a1b5b016f62dcfabd87af9b9 else 0) else (if j < 774 then (if j = 773 then 0x800015f25f9816abad7c601d3af171b51b6 else 0) else (if j = 774 then 0x800014d227ac58abf97a605e9ac171b4dac else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 131 oHint uHint (131+k)) 640 12 := by
  decide +kernel


theorem checked : Rows 131 132 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row131

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
