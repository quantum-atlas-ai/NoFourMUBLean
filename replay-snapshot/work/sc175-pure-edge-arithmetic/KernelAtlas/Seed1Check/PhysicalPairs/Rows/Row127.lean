import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row127

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x50ac0899c3d12bc5c8b23359ba23ff451f1 else 0) else (if j < 405 then (if j = 404 then 0x522d6885d6d82be5749d2ddb39dfff44e00 else 0) else (if j = 405 then 0x4c6c58d5b8d6298610af2e19da5bff40a04 else 0))) else (if j < 407 then (if j = 406 then 0x4e2db8d9bfdd6b35609d251c0a47ff3fa0e else 0) else (if j < 408 then (if j = 407 then 0x4eac78e1aad6ec3584af2b9b3a83ff401f2 else 0) else (if j = 408 then 0x4b2b192d92d3ea05e8ca2f595acbff405ee else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x502bd899b6db28e5ccc6305bc9ffff3f1fa else 0) else (if j < 411 then (if j = 410 then 0x516d8871cde1e98574ac291d89bbff3e60f else 0) else (if j = 411 then 0x4b6bb8fd97e067c5d8cb29dc0a6bff3b203 else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x49ea690d92dae61668d731d9ea83ff3c9fa else 0) else (if j = 413 then 0x45eab9856cdfe66638d5295a2b13ff3a1fc else 0)) else (if j < 415 then (if j = 414 then 0x4c2b08c994d9e8d644c7305b0a7bff3b9f5 else 0) else (if j = 415 then 0x4f6d586db7df6c257ca4271dda43ff39204 else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x2da28a945e36b6a48b9e930eb323c50cbff else 0) else (if j < 660 then (if j = 659 then 0x5013277f976ecef5ae6e2ea7c769ee3cbff else 0) else (if j = 660 then 0x579238278f619065ba692ee9f715e13c3ff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x5a1207e3726d8f153e9a322896c9d8457ff else 0) else (if j = 662 then 0x4953779bb5734d64f28023e6e7ea023dbff else 0)) else (if j < 664 then (if j = 663 then 0x4f92f77f9575cc6526a12d66f761e743bff else 0) else (if j = 664 then 0x509307e79f6a4f252a7c29685785ee3dbff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x4d1207cbb96cce45865521e877aa1338bff else 0) else (if j < 667 then (if j = 666 then 0x4d51f7fbb06d0c156e7c22e8f7a2043a3ff else 0) else (if j = 667 then 0x51d1a84faf638e95427222aa0789fb397ff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x565117e393688f35da622aa9e715f63afff else 0) else (if j = 669 then 0x56d1a7bf7b758d24b2bc2d6796f9e1493ff else 0)) else (if j < 671 then (if j = 670 then 0x4d91b7db7c868ea2c2d61de78805fd40fff else 0) else (if j = 671 then 0x61d067974c6e52d48ac430ea762de0477ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 386 then (if j < 157 then (if j < 145 then (if j < 135 then (if j < 130 then (if j < 129 then (if j = 128 then 0x8000183691781a7a1d557de7c63a5d63618 else 0) else (if j = 129 then 0x800017d6848c5c0949457e27e6565766605 else 0)) else (if j < 133 then (if j = 130 then 0x800017aa6580db5909b67e68e6725c5f206 else 0) else (if j < 134 then (if j = 133 then 0x800018424f83d6f73e548beb1801c856600 else 0) else (if j = 134 then 0x800019367b929695ee078ceb67a9e9561f3 else 0)))) else (if j < 137 then (if j < 136 then (if j = 135 then 0x800017fea18ad117c63388ec3851c6529fa else 0) else (if j = 136 then 0x800016ca7278d4b9525c89ac088da455dfe else 0)) else (if j < 138 then (if j = 137 then 0x800017764293d827ba218a2ad85dbe599f5 else 0) else (if j < 144 then (if j = 138 then 0x800017fea09dd4f6a5ee876bc825d658dee else 0) else (if j = 144 then 0x8000153a8243a279ce89442e2322be96e2c else 0))))) else (if j < 152 then (if j < 147 then (if j < 146 then (if j = 145 then 0x800015ea5b3c6478a6ce462e132ac196e1f else 0) else (if j = 146 then 0x800014ba8d59a429365146ed8332ad94640 else 0)) else (if j < 149 then (if j = 147 then 0x800014aa484ee679a684472d8302c495630 else 0) else (if j < 150 then (if j = 149 then 0x8000161e6e56e3b8a25149acf3b6a491e30 else 0) else (if j = 150 then 0x800015fe3858a3b846a04feac3da9096e32 else 0)))) else (if j < 154 then (if j < 153 then (if j = 152 then 0x8000188a6b859b08b58283288682545e9ff else 0) else (if j = 153 then 0x8000184a8294d7f771c1826a36ea3457209 else 0)) else (if j < 155 then (if j = 154 then 0x8000193a7c8995e6d1ff876b0706284fa0d else 0) else (if j < 156 then (if j = 155 then 0x800018b24b94daf6f5cd86e9c6e642591e9 else 0) else (if j = 156 then 0x800019e23c8695550e9b8bac776621469f8 else 0)))))) else (if j < 191 then (if j < 162 then (if j < 159 then (if j < 158 then (if j = 157 then 0x800019564c7c97f65a5887eb66fe324ea00 else 0) else (if j = 158 then 0x80001842378b9bc795ec83a986be545a5ee else 0)) else (if j < 160 then (if j = 159 then 0x800018ea687658a811f685e8c6de3757e12 else 0) else (if j < 161 then (if j = 160 then 0x8000187a8f8397d7e5d081ea76b23257219 else 0) else (if j = 161 then 0x800018f655859be735cf8829c6a6425adee else 0)))) else (if j < 164 then (if j < 163 then (if j = 162 then 0x800018ce5c8d18260e3a862bc7162b4f9fe else 0) else (if j = 163 then 0x800018c21a8e9b16024d87ea97223d541e3 else 0)) else (if j < 189 then (if j = 164 then 0x8000196a468fd9d5c2178d2a173625541e8 else 0) else (if j < 190 then (if j = 189 then 0x800018327e7b14a872258cebf829c5541f2 else 0) else (if j = 190 then 0x80001816b391119811e589ac5859ce541e7 else 0))))) else (if j < 229 then (if j < 193 then (if j < 192 then (if j = 191 then 0x800016b2498a58c91a128a2b2899a75b1ee else 0) else (if j = 192 then 0x800018468f8916f6fa0e8aec27d1d057df4 else 0)) else (if j < 194 then (if j = 193 then 0x80001682959314f87e1188ab28c5a25b5f1 else 0) else (if j < 207 then (if j = 194 then 0x800017c2a385d5f871db8bac183dbd58de7 else 0) else (if j = 207 then 0x803508cd534ff90721e45d202543ff70975 else 0)))) else (if j < 232 then (if j < 231 then (if j = 229 then 0x80001c6a954d5db8e90b80a203da90b4184 else 0) else (if j = 231 then 0x80001b5ac63e226934fd7b2253aa8fb6d94 else 0)) else (if j < 384 then (if j = 232 then 0x80001c028156e2e880da812253c2abafd76 else 0) else (if j < 385 then (if j = 384 then 0x800016011b8c2c3892494896299e529466f else 0) else (if j = 385 then 0x800016ad608ea6681e4a4d18297a568e25c else 0))))))) else (if j < 585 then (if j < 512 then (if j < 469 then (if j < 388 then (if j < 387 then (if j = 386 then 0x80001561628de7293e4c4a5699826191267 else 0) else (if j = 387 then 0x8000161981992468d2184d17e96e608f255 else 0)) else (if j < 466 then (if j = 388 then 0x80001570fc91e94a323f44d5c9be539467c else 0) else (if j < 467 then (if j = 466 then 0x800015b56d966657b2794a1719866b8ea60 else 0) else (if j = 467 then 0x8000159d0e95a6693282449659ba5f9067a else 0)))) else (if j < 471 then (if j < 470 then (if j = 469 then 0x800016116e9da0f89e614998098e688c65c else 0) else (if j = 470 then 0x8000153d8092e198e69149d7397e718c264 else 0)) else (if j < 510 then (if j = 471 then 0x800014fda99ea138b65b4c176966788d654 else 0) else (if j < 511 then (if j = 510 then 0x803ffb90d4abcf8aa5fea461d51ee83fa21 else 0) else (if j = 511 then 0x8000185e775ee31d287ca1a9a5b29f788f6 else 0))))) else (if j < 518 then (if j < 515 then (if j < 513 then (if j = 512 then 0x800017f68c59e1feb047a22aa5a2ba728e4 else 0) else (if j = 513 then 0x80001906605c21cb1110a02855d2867f905 else 0)) else (if j < 516 then (if j = 515 then 0x800019e25b572438c15fa2a815e2698210e else 0) else (if j < 517 then (if j = 516 then 0x800018c27650663bd4c3a32965b6a37b0e5 else 0) else (if j = 517 then 0x8000197e545b267aa8d2a528859a8f7d8fb else 0)))) else (if j < 536 then (if j < 519 then (if j = 518 then 0x800019166a5de69b10afa32985b28f78d00 else 0) else (if j = 519 then 0x80001a4e525ba066fde7a026962a3c88534 else 0)) else (if j < 555 then (if j = 536 then 0x80377437ffa957a65d438f773715e65e136 else 0) else (if j < 584 then (if j = 555 then 0x800016a34b9815a841404fdc191dd0892bb else 0) else (if j = 584 then 0x800a06c6537899fffc7b94a6a65a8e76549 else 0)))))) else (if j < 612 then (if j < 591 then (if j < 587 then (if j < 586 then (if j = 585 then 0x8000170a72679ecf78639ca8c5aabb794fa else 0) else (if j = 586 then 0x8002876281679f1ffc189fa8f5aabf75cf4 else 0)) else (if j < 588 then (if j = 587 then 0x800ec6ca3f80539ffcd490e576b27d74d6c else 0) else (if j < 590 then (if j = 588 then 0x8006473e7a67db7ffc629b6885f6b672d0e else 0) else (if j = 590 then 0x8000187a4969a24d1888a067e592a67c507 else 0)))) else (if j < 609 then (if j < 608 then (if j = 591 then 0x8000185e7260e38e1c36a429757abb768e8 else 0) else (if j = 608 then 0x800016522e936538e56385e9b966415b947 else 0)) else (if j < 610 then (if j = 609 then 0x800017cdf789e5d8b16689e8794a3e58961 else 0) else (if j < 611 then (if j = 610 then 0x800016c66c9ae097918784a8a966345f95d else 0) else (if j = 611 then 0x80001742488e6188557e87e90946345cd5d else 0))))) else (if j < 617 then (if j < 614 then (if j < 613 then (if j = 612 then 0x80001612399d6149c94485aab97a315c53f else 0) else (if j = 613 then 0x800016ce7ab19c782d3582e9699a295d95d else 0)) else (if j < 615 then (if j = 614 then 0x800017f274a3db57d15186a8c966255c171 else 0) else (if j < 616 then (if j = 615 then 0x8000188e7f9d5f36316586e7695a315b981 else 0) else (if j = 616 then 0x800017a6359c6468511586e969763e55d5e else 0)))) else (if j < 658 then (if j < 618 then (if j = 617 then 0x80001842208c2676f17a8ba5899a2f5c976 else 0) else (if j = 618 then 0x80001869fba9e1a835178d251a4a025dd72 else 0)) else (if j < 703 then (if j = 658 then 0x800016d96b45e8dcc60583e334bb7871951 else 0) else (if j < 705 then (if j = 703 then 0x803964fe446d577e4dc07bd8a44a18ffd5f else 0) else (if j = 705 then 0x803a58edc74c982d6df08259644208ffd4c else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 127 oHint uHint (127+k)) 640 16 := by
  decide +kernel


theorem checked : Rows 127 128 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row127

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
