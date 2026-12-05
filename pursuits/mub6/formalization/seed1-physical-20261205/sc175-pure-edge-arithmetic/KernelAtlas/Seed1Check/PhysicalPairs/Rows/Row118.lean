import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row118

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x4cea688dd2d4a9a5f0b04199395fff481e5 else 0) else (if j < 405 then (if j = 404 then 0x4e2bd871e6db69a5a89b3cdaf917ff461f5 else 0) else (if j = 405 then 0x48aaa8c5c8d9a7463cae3d594993ff429fa else 0))) else (if j < 407 then (if j = 406 then 0x49abd8d1cee028d5a49a359b5983ff40e02 else 0) else (if j < 408 then (if j = 407 then 0x4a2a78edbad8ea15c4a73b1a09c3ff43de7 else 0) else (if j = 408 then 0x47293931a2d6a80614c43e184a0bff449e2 else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x4c6a5885c7dea6d5f0c43f1b793bff411ed else 0) else (if j < 411 then (if j = 410 then 0x4d6c085ddee5a725a4aa389d88f3ff3e202 else 0) else (if j = 411 then 0x47a9f8eda8e3a5a600c8399b69abff3cdf6 else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x46a8c8f1a4de642680d7409979bbff3f1ee else 0) else (if j = 413 then 0x4228b97d7ee2249664cf38d90a57ff3d1f2 else 0)) else (if j < 415 then (if j = 414 then 0x486928c5a6dc66c668c33f1a49b7ff3f1e8 else 0) else (if j = 415 then 0x4b6b4879c8e0a985c8a037dd396fff3c5f2 else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x2a609ab45c32b6946fae9a501273ff053da else 0) else (if j < 660 then (if j = 659 then 0x5290e757936a4e15a69e2ea9f715f7367ff else 0) else (if j = 660 then 0x58d037f3905c8fc5aa972dec96f1e8323ff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x5bd017ab6f69cea522c9316ae6a1df3d3ff else 0) else (if j = 662 then 0x4d90e783aa6ecc2502b22568c766093a7ff else 0)) else (if j < 664 then (if j = 663 then 0x5310b75f8e714b8526cf2e28d6f9f03f3ff else 0) else (if j = 664 then 0x5310b7c39b658e3526ad292aa735f636fff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x50cf67b7b2678ce5928922aae72a1b33fff else 0) else (if j < 667 then (if j = 666 then 0x514f67dbac678aa57eb0236b472a0b353ff else 0) else (if j = 667 then 0x544f282bb05d4d653ea5216cd7320531fff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x588ec7af94634e35d29529ac96ca0032bff else 0) else (if j = 669 then 0x598f878b76718c849aee2ca9a6ade943bff else 0)) else (if j < 671 then (if j = 670 then 0x4e8ea76b7d820d027f2b17ea779a183a7ff else 0) else (if j = 671 then 0x620e271b4e6951f4570d2bedf5f5f73b7ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 273 then (if j < 154 then (if j < 140 then (if j < 135 then (if j < 130 then (if j < 129 then (if j = 128 then 0x800018769b78d8d9dd6088a716bdf95a25f else 0) else (if j = 129 then 0x8000181e928cda59114c88e726d9f25d250 else 0)) else (if j < 133 then (if j = 130 then 0x800017f26d8099d8c5c588e81709f55664e else 0) else (if j < 134 then (if j = 133 then 0x800017f6388456e792669167b9455256e44 else 0) else (if j = 134 then 0x8000190664929666461892e7e8d97457e35 else 0)))) else (if j < 137 then (if j < 136 then (if j = 135 then 0x800017ba8b8a90d822478ee899994e5423d else 0) else (if j = 136 then 0x800016725c7954c9ae6f8ea869e52b56244 else 0)) else (if j < 138 then (if j = 137 then 0x80001726279498281a348f6719ad455b23b else 0) else (if j < 139 then (if j = 138 then 0x800017ba8a9e14b702028da7f9695a5b234 else 0) else (if j = 139 then 0x800013da8d4aa5ea4e6151eb63b66390272 else 0))))) else (if j < 147 then (if j < 144 then (if j < 141 then (if j = 140 then 0x800014b2b257a559ae0252ab34324b8ba7d else 0) else (if j = 141 then 0x8000133e966167e9aa2b546ae3d2528d286 else 0)) else (if j < 145 then (if j = 144 then 0x80001582734e61c9628055aa943a4d8fe66 else 0) else (if j < 146 then (if j = 145 then 0x8000162e4c47e3d836c456ea643e519065b else 0) else (if j = 146 then 0x800015027f62e3a8d64757ea34523f8c678 else 0)))) else (if j < 149 then (if j < 148 then (if j = 147 then 0x800014fa3a59a5e93679586a0422538da6b else 0) else (if j = 148 then 0x80001466845668688e61546af3e6568d27b else 0)) else (if j < 152 then (if j = 149 then 0x8000165a5f60a34846475a29a4ca3c8a665 else 0) else (if j < 153 then (if j = 152 then 0x800018c67685d968798c8da7a715ee55a48 else 0) else (if j = 153 then 0x800018928e95164741c68ca9877dcf4da52 else 0)))))) else (if j < 164 then (if j < 159 then (if j < 156 then (if j < 155 then (if j = 154 then 0x80001972868a5466a206912a57a5c546252 else 0) else (if j = 155 then 0x800018f258949956c5d490e8e77ddb50635 else 0)) else (if j < 157 then (if j = 156 then 0x80001a12448693e4eea394eba815bc3e23c else 0) else (if j < 158 then (if j = 157 then 0x8000198a527c96a62a64916a97adcc46245 else 0) else (if j = 158 then 0x80001882408ada375dfa8da89759eb52238 else 0)))) else (if j < 161 then (if j < 160 then (if j = 159 then 0x800019266e775737ca058da8f749ef4fa3f else 0) else (if j = 160 then 0x800018ba98841657add98be9d745d14de5d else 0)) else (if j < 162 then (if j = 161 then 0x8000192e5f859a66fdd991a8e741dd52636 else 0) else (if j < 163 then (if j = 162 then 0x8000190e648cd6a5e2438feaf7bdc646a44 else 0) else (if j = 163 then 0x800018fe238d99a5d65990a9e7b9dd4c625 else 0))))) else (if j < 193 then (if j < 190 then (if j < 189 then (if j = 164 then 0x800019a251901855921d94e9d7b5d44c220 else 0) else (if j = 189 then 0x800017f6677a9488d236926879714d55236 else 0)) else (if j < 191 then (if j = 190 then 0x800017de9c90d14875f68fa889a1525662e else 0) else (if j < 192 then (if j = 191 then 0x8000165a2e8b18d97e258f2769f12e5c635 else 0) else (if j = 192 then 0x800018027a8896e74e2090a8a90d5959238 else 0)))) else (if j < 231 then (if j < 194 then (if j = 193 then 0x8000162a7e9394e8de258be819ed425e221 else 0) else (if j < 229 then (if j = 194 then 0x800017868d8555e8d1ea9068b9714e5ae24 else 0) else (if j = 229 then 0x80001c469c4b1cd8e524835e647a16b3a07 else 0))) else (if j < 232 then (if j = 231 then 0x80001b1acb3d21b9291a7ddec45a16b4a18 else 0) else (if j < 272 then (if j = 232 then 0x80001bce8955622874f5841ec46a2faf1f8 else 0) else (if j = 272 then 0x8000185551a0c12d6eaea4584a4cae786ce else 0))))))) else (if j < 510 then (if j < 308 then (if j < 278 then (if j < 275 then (if j < 274 then (if j = 273 then 0x8006d781ac98801e568099d999b90278ab2 else 0) else (if j = 274 then 0x8000199562950ed9ca89a498d9c8d57eea3 else 0)) else (if j < 276 then (if j = 275 then 0x8000187d7d94499bee819fd8c9c8d97ceb9 else 0) else (if j < 277 then (if j = 276 then 0x80012809649f801e1a99a1988a1cbc7a2cb else 0) else (if j = 277 then 0x800019757492c8ab867aa55809b8cc7f6b7 else 0)))) else (if j < 280 then (if j < 279 then (if j = 278 then 0x8000192d648e9339c676a0998980e4812a0 else 0) else (if j = 279 then 0x800019856d965728b23ea0da098cf082685 else 0)) else (if j < 282 then (if j = 280 then 0x8000191176974ebae648a11929bcde7faa3 else 0) else (if j < 291 then (if j = 282 then 0x800019f95d931897b667a359f970f08367f else 0) else (if j = 291 then 0x80001a3d5891d8189630a4d9594ce586a89 else 0))))) else (if j < 386 then (if j < 378 then (if j < 312 then (if j = 308 then 0x80019711969a001ee2889b18a9d4dc7a6d3 else 0) else (if j = 312 then 0x80001961809597c981f99f5a096cfa84e7f else 0)) else (if j < 384 then (if j = 378 then 0x803709513f545d06d7985cd877595d757ff else 0) else (if j < 385 then (if j = 384 then 0x800015ed078a2d58aa514f11ca420393ec3 else 0) else (if j = 385 then 0x800016a5518da7482e4d53141a0e098eaaa else 0)))) else (if j < 469 then (if j < 387 then (if j = 386 then 0x8000153d548c28096a5150d23a1a1291ab9 else 0) else (if j < 466 then (if j = 387 then 0x800016057698e508ee175353c9fe128fea5 else 0) else (if j = 466 then 0x800015955f95a747be7f50d2aa1a198feb4 else 0))) else (if j < 470 then (if j = 469 then 0x800015fd5f9da198ba625013ba1a188e2ac else 0) else (if j < 471 then (if j = 470 then 0x800015157291a27912975052ca0e218e6b5 else 0) else (if j = 471 then 0x800014d5a09ea1d8d65d529309ee288f6a6 else 0)))))) else (if j < 610 then (if j < 558 then (if j < 554 then (if j < 540 then (if j = 510 then 0x803ffc00cba650cb11d1b16174f69f4662a else 0) else (if j = 540 then 0x800016870c9ad797a58056d969559d882f2 else 0)) else (if j < 555 then (if j = 554 then 0x800016f71684555901805bd8d905968aafa else 0) else (if j < 557 then (if j = 555 then 0x80001697639554485146539919599888b05 else 0) else (if j = 557 then 0x800015e3158d1528b9ba5a98c90d918b6ff else 0)))) else (if j < 588 then (if j < 560 then (if j = 558 then 0x800015bb1f9cd9a7bd71539a196996876f9 else 0) else (if j = 560 then 0x8000163b258457b91575589989159189eff else 0)) else (if j < 608 then (if j = 588 then 0x800257727b67db1ffc5ba267268e5a7353e else 0) else (if j < 609 then (if j = 608 then 0x800016ea1d95e49875688e631a59e057dc3 else 0) else (if j = 609 then 0x8000186de48ba568416992620a35e054dd9 else 0))))) else (if j < 616 then (if j < 612 then (if j < 611 then (if j = 610 then 0x8000175e669e1f36f9938d21da5dd45b1dc else 0) else (if j = 611 then 0x800017e23e912077d18490625a39d5585d9 else 0)) else (if j < 614 then (if j = 612 then 0x8000169e2ca21ff96d458e640a81ce579bb else 0) else (if j < 615 then (if j = 614 then 0x8000188671a819a745598f61ea71c4569f0 else 0) else (if j = 615 then 0x8000192e7ca01dd591708f209a4dd7569fe else 0)))) else (if j < 658 then (if j < 617 then (if j = 616 then 0x80001846289ee387dd168f62da69e0515da else 0) else (if j < 618 then (if j = 617 then 0x800018de118da5f6698490605a31fe5a5cc else 0) else (if j = 618 then 0x800018adeeaea087b9308ea0eac1f55b5a8 else 0))) else (if j < 703 then (if j = 658 then 0x800017356c4ba5ec8e138c6275031f79565 else 0) else (if j < 705 then (if j = 703 then 0x803864ea6a63988e2db98314650199ffdda else 0) else (if j = 705 then 0x80398886133dd98d71e1891485197affdda else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 118 oHint uHint (118+k)) 656 9 := by
  decide +kernel


theorem checked : Rows 118 119 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row118

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
