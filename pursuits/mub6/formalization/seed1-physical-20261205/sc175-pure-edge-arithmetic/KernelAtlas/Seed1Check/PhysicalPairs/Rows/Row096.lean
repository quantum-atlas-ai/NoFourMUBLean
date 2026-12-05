import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row096

private def oHint (j : Nat) : Nat := (if j < 636 then (if j < 391 then (if j < 382 then (if j < 380 then (if j = 379 then 0x4c8dd39dadffe282ce872fb9b6bb0729628 else 0) else (if j < 381 then (if j = 380 then 0x498e43b1d5ffe2c2ea4e3038d66f1e2fa19 else 0) else (if j = 381 then 0x4f8d13fde8ffe4c1526c2dfbe65aeb32e1b else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x538ab33deeffdf827ea12ebe467ed523e39 else 0) else (if j = 383 then 0x4d8ce3b20effe3022e4330baa6270a33a11 else 0)) else (if j < 390 then (if j = 389 then 0x47d0534da0ffe1241e6e3674c7074a27a0d else 0) else (if j = 390 then 0x484eb339bdffe0f44251377576cf55291fc else 0)))) else (if j < 394 then (if j < 392 then (if j = 391 then 0x494f5369e3ffe44296533376e6a7352fe03 else 0) else (if j < 393 then (if j = 392 then 0x485052ddbbffe363ca643af3372b692a1e4 else 0) else (if j = 393 then 0x471003adc3ffe5e2fe303673f6df6c32dd6 else 0))) else (if j < 396 then (if j < 395 then (if j = 394 then 0x4d8c43619affe1936a9130fa06fb1b22a14 else 0) else (if j = 395 then 0x4fcd7335aeffe34286a733f9270f1625a0c else 0)) else (if j < 397 then (if j = 396 then 0x4d0d02c9deffdea3f28434b906c32122221 else 0) else (if j = 397 then 0x43cb935a1effe462861e2a3ab64368281f0 else 0))))) else (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0x542bdcaa8a6944f9d5fe75edf0062a83af1 else 0) else (if j < 638 then (if j = 637 then 0x4dea0c42917700799e326e6d40063d7f319 else 0) else (if j = 638 then 0x62aebd8e8b57ca9b05648a2bd005f594eb2 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x58ed5d1aa558098a35aa7badb0061588edd else 0) else (if j = 640 then 0x52ab3cb6ab6c823a6dd6762c10062d84707 else 0)) else (if j < 642 then (if j = 641 then 0x48693be69f7500d91a5a66ae20064978f38 else 0) else (if j = 642 then 0x4aa91bba987880191e6c696d80424979327 else 0)))) else (if j < 707 then (if j < 644 then (if j = 643 then 0x49a6cb0e9a814018b689646bd0d65076338 else 0) else (if j < 645 then (if j = 644 then 0x4ca65ad6968480189e95666b014a4e76b23 else 0) else (if j = 645 then 0x59ad0ce29264457a69d27f6c80061e88ad9 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x4d696c127178004966686dedf0064281b05 else 0) else (if j = 708 then 0x4f248a6285878018aab0672a01b64f7a309 else 0)) else (if j < 710 then (if j = 709 then 0x4a263ace7682c0188ebd64ec70da5179721 else 0) else (if j = 710 then 0x412357dabb8dc0161fa0556da13a646af60 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 227 then (if j < 162 then (if j < 142 then (if j < 127 then (if j < 118 then (if j = 117 then 0x803f837f5e3e1f08f6885af2100663a7254 else 0) else (if j < 119 then (if j = 118 then 0x803ff4af701d608822cb57b2807a60a5a45 else 0) else (if j = 119 then 0x803ff37f9e3824d7da4b5c31102657a6a65 else 0))) else (if j < 139 then (if j = 127 then 0x803ff3878019aa08d24f5e3010a24ea8252 else 0) else (if j < 140 then (if j = 139 then 0x800017fe3a859bd95d9b8c2325fe36821e0 else 0) else (if j = 140 then 0x8000188e678ada2919608ea3760a1d811eb else 0)))) else (if j < 146 then (if j < 143 then (if j = 142 then 0x800017624b99160782338c651975476a23a else 0) else (if j < 144 then (if j = 143 then 0x80001686348e1628be638aa549c93066e48 else 0) else (if j = 144 then 0x800018c655849788a1c68ee4865e1f749f4 else 0))) else (if j < 157 then (if j < 151 then (if j = 146 then 0x8000185e5593190831ab8ee466761878de5 else 0) else (if j = 151 then 0x800017b61992d6381a448de499914a66e3b else 0)) else (if j < 158 then (if j = 157 then 0x8000163e334d210842ed64e5247a40b2df3 else 0) else (if j = 158 then 0x8000153a375e2348da9c65a5043a50af5fd else 0))))) else (if j < 199 then (if j < 168 then (if j < 163 then (if j = 162 then 0x8000158e4f5da1f82eb265a5544a43afe00 else 0) else (if j < 165 then (if j = 163 then 0x800015d2185de2f7fed46764c46a41af9fd else 0) else (if j = 165 then 0x8000196aa23bdce7ce4e7b25f3c6149f230 else 0))) else (if j < 196 then (if j = 168 then 0x8000194ef21f1e978a6c80e5031e14a4a39 else 0) else (if j < 197 then (if j = 196 then 0x800016ce769d5218aa0e8ae549e1366ae30 else 0) else (if j = 197 then 0x800015e244a0d97852108964e9c92c6fa3a else 0)))) else (if j < 204 then (if j < 200 then (if j = 199 then 0x8000152645939779f22e88a56a29156c63e else 0) else (if j < 201 then (if j = 200 then 0x800016320a945b08ca368a64a9c52f6c243 else 0) else (if j = 201 then 0x800016ea6e84d34966368be639b13467635 else 0))) else (if j < 221 then (if j < 205 then (if j = 204 then 0x8000162e1c82d57a4a6a8aa52a212264a48 else 0) else (if j = 205 then 0x800017be648f12389a228de599954966a2e else 0)) else (if j < 222 then (if j = 221 then 0x80001976b659e0a8356b865c23e231c45e7 else 0) else (if j = 222 then 0x800019d2c64aa3189143845c73c63ac79db else 0)))))) else (if j < 522 then (if j < 251 then (if j < 244 then (if j < 242 then (if j = 227 then 0x80001baece5f9808652c8bdca3ce2ec69c8 else 0) else (if j < 243 then (if j = 242 then 0x800019d279495f26de407ae62412119b62c else 0) else (if j = 243 then 0x800019a2d43d1dd71e267d2583b6099fe39 else 0))) else (if j < 247 then (if j = 244 then 0x8000190eba435fd6e6397ca593d2159da31 else 0) else (if j < 249 then (if j = 247 then 0x80001a6ac82e21d63e317ee543a20da1233 else 0) else (if j = 249 then 0x80001a231327dd66764b81e5b32600a2247 else 0)))) else (if j < 259 then (if j < 252 then (if j = 251 then 0x8000177b503a1d972e417ea683221ba0a34 else 0) else (if j < 254 then (if j = 252 then 0x80001a0255442167961878a4e43a1aa0622 else 0) else (if j = 254 then 0x80001ab64632a1175a557a65e3f2189f622 else 0))) else (if j < 292 then (if j < 264 then (if j = 259 then 0x80001b7e8c3120e59e547be763ea0a9ae29 else 0) else (if j = 264 then 0x80001bc28133df650e7d7ba8c3ba099ae20 else 0)) else (if j < 520 then (if j = 292 then 0x803ffc41a188234a107936e5b7f62a5df27 else 0) else (if j = 520 then 0x803113bbff8499c961198eefe87da267976 else 0))))) else (if j < 549 then (if j < 525 then (if j < 523 then (if j = 522 then 0x80328477ff855c1908da8ff118c18b6696b else 0) else (if j < 524 then (if j = 523 then 0x803353a3ff815c49111990f268c58966153 else 0) else (if j = 524 then 0x8033c39bff909d686cf39072689d8366563 else 0))) else (if j < 526 then (if j = 525 then 0x8032b3b3ff879999012b90f158bd9866157 else 0) else (if j < 547 then (if j = 526 then 0x8035c46bff8b5e4824d9917398e97367944 else 0) else (if j = 547 then 0x803ffe29d0890c75765b47a10756ff98598 else 0)))) else (if j < 587 then (if j < 550 then (if j = 549 then 0x803ffcd5bf974ec67e224d6146c6ffa217d else 0) else (if j < 569 then (if j = 550 then 0x803ffd0db28c48f752754a60f6eb1a96d94 else 0) else (if j = 569 then 0x80001646f59355390d925e1817b1d796ae1 else 0))) else (if j < 592 then (if j < 588 then (if j = 587 then 0x800656923a76612ffc3597a18626868995c else 0) else (if j = 588 then 0x800017662a576f1d705199e0753ed59192b else 0)) else (if j < 600 then (if j = 592 then 0x80001879a96ba7999da9941f1526dd93d4a else 0) else (if j = 600 then 0x80351387ff949d87f90491b3c8d57863950 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 96 oHint uHint (96+k)) 672 15 := by
  decide +kernel


theorem checked : Rows 96 97 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row096

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
