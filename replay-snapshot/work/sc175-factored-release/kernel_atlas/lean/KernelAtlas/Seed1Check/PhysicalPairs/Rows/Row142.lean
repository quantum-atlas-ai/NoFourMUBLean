import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row142

private def oHint (j : Nat) : Nat := (if j < 162 then (if j < 157 then (if j < 154 then (if j < 153 then (if j = 152 then 0xaf9d9a02249d619b3001a68a664a01b5e6f else 0) else (if j = 153 then 0xb51dea2a26a6202ad801a8885631febe273 else 0)) else (if j < 155 then (if j = 154 then 0xb35d09be0aada2aa9c01ac87b68219b1672 else 0) else (if j < 156 then (if j = 155 then 0xb4dcba69f8b0a3a9cc01aac7a66e0db7675 else 0) else (if j = 156 then 0xbf5aca31afcbe618ec01b9c1c6ae42aea7b else 0)))) else (if j < 159 then (if j < 158 then (if j = 157 then 0xb89d79d5efb3631a8001b20636421eb2e7b else 0) else (if j = 158 then 0xb81daa5e08a7e17ab001ad07a5f5fcbee7d else 0)) else (if j < 160 then (if j = 159 then 0xb49de9ce1d9a20dbe401ad08461a0cb6e76 else 0) else (if j < 161 then (if j = 160 then 0xb3dee9be2b9edfabc001a8c8a62e08baa71 else 0) else (if j = 161 then 0xb29e0a29fbaba3ca4801a9c8e66612b2e71 else 0))))) else (if j < 778 then (if j < 164 then (if j < 163 then (if j = 162 then 0xbb9e0a2dfab4e1ea3801b14566220ebd27c else 0) else (if j = 163 then 0xc09cbad9c7bd63c95c01b583760a14bf684 else 0)) else (if j < 766 then (if j = 164 then 0xb7db2a65c6c0a708d001ae84a6ea3fad670 else 0) else (if j < 767 then (if j = 766 then 0x6ecb26b3ff2dcdb9f252cb6152ecb9647e3 else 0) else (if j = 767 then 0x79496703ff29503ac1f4d82112e08f6e7ba else 0)))) else (if j < 780 then (if j < 779 then (if j = 778 then 0x7209b6f7ff30cc99da4bd2a172f4b65e3dd else 0) else (if j = 779 then 0x7d4a9693ff314ebaa211d420d2b0a972fb0 else 0)) else (if j < 781 then (if j = 780 then 0x8007f6fbff32cd2a6615e0e102b89f65fb2 else 0) else (if j < 782 then (if j = 781 then 0x76caa743ff364e692233cd5f92c0cd6a3d6 else 0) else (if j = 782 then 0x8589274bff368f59bdfadc5ef284b872ba8 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 587 then (if j < 212 then (if j < 179 then (if j < 173 then (if j < 170 then (if j = 169 then 0x8008ff8dbf0067358e7d9b18f6ca6365e4d else 0) else (if j < 171 then (if j = 170 then 0x800f5fc1bf006815965e93599742516da34 else 0) else (if j = 171 then 0x80001f35b202e7860272a39636aa746265e else 0))) else (if j < 175 then (if j < 174 then (if j = 173 then 0x80001db9901e25f67e83a497d66e705f267 else 0) else (if j = 174 then 0x80001f218a1867d4de8fa3183626845be6e else 0)) else (if j < 176 then (if j = 175 then 0x80001ef58311e715aa94a7d8164e735c263 else 0) else (if j = 176 then 0x80001d697d2fe4b5d2a4a45976226f5d66b else 0)))) else (if j < 208 then (if j < 183 then (if j < 182 then (if j = 179 then 0x80001d8da42567863257a0d7368e7862663 else 0) else (if j = 182 then 0x80001c31604126b69678a398f642745d26d else 0)) else (if j < 207 then (if j = 183 then 0x80001cb95d3da6066e7ea61936426a5da64 else 0) else (if j = 207 then 0x803ff44aadbc1ae9355d7f20747e205d34f else 0))) else (if j < 210 then (if j < 209 then (if j = 208 then 0x803ff4cae7a5de58415f7660f48e1065759 else 0) else (if j = 209 then 0x803ff44eb4d25559a5387fa1544a215ab50 else 0)) else (if j < 211 then (if j = 210 then 0x803ff4beeabad988b53b7761f456126235a else 0) else (if j = 211 then 0x803ff49285beda4a71237d620429ec63b6c else 0))))) else (if j < 337 then (if j < 270 then (if j < 214 then (if j < 213 then (if j = 212 then 0x803ff55ae6a55e29150c73a1d465f166b76 else 0) else (if j = 213 then 0x803ff512cfce53b9e9047923241a0060364 else 0)) else (if j < 264 then (if j = 214 then 0x803ff632b5b01769b1217762e471f55f76a else 0) else (if j = 264 then 0x803c9ffcee789b638e8f4ee9593d55a89d9 else 0))) else (if j < 277 then (if j < 275 then (if j = 270 then 0x80367ffd986fdd867934d0e0889d88499d0 else 0) else (if j = 275 then 0x8033e5da396a401ee2e299a29560fe95ec6 else 0)) else (if j < 309 then (if j = 277 then 0x803547864260001e42bd97e3d564ed952cf else 0) else (if j = 309 then 0x8037d6665053c01ec308a063a518bb972f0 else 0)))) else (if j < 420 then (if j < 353 then (if j < 351 then (if j = 337 then 0x80001525f9a4e3c77a1466a1e8adb2b658a else 0) else (if j = 351 then 0x800d44a66e93218ffc016e20784df7a21a8 else 0)) else (if j < 397 then (if j = 353 then 0x8009d46a6194273ef4016ca12895fba318e else 0) else (if j = 397 then 0x800014c6b128aaaa264d4da7e4e65a93e5d else 0))) else (if j < 439 then (if j < 433 then (if j = 420 then 0x80001b0a24b457d435c88da3ea76825f0df else 0) else (if j = 433 then 0x803835a14882db17b3ac6a947716603c3ff else 0)) else (if j < 510 then (if j = 439 then 0x803875ad149e98f6fbba691586ca543fbff else 0) else (if j = 510 then 0x803ff571738567e84286711ea9ce9f11aef else 0)))))) else (if j < 711 then (if j < 660 then (if j < 622 then (if j < 620 then (if j < 619 then (if j = 587 then 0x800964d5d9aa913ffd317fda38fa2b52a9f else 0) else (if j = 619 then 0x800019ce756f608775819de438b1807c998 else 0)) else (if j < 621 then (if j = 620 then 0x8000195e658c1a97a9899b216911857adc1 else 0) else (if j = 621 then 0x80001a2e53851e97a145a02258e5727adba else 0))) else (if j < 626 then (if j < 624 then (if j = 622 then 0x800019723b7aa08855699d2328cd737f9ad else 0) else (if j = 624 then 0x8000193e5f7ddc287d819b6298cd7f809ae else 0)) else (if j < 627 then (if j = 626 then 0x800019822690dbd825759d2059297f7b1ce else 0) else (if j = 627 then 0x8000199235939a18d5469d60b905737e9d0 else 0)))) else (if j < 666 then (if j < 664 then (if j < 662 then (if j = 660 then 0x800018ce896764a751878024890989809e4 else 0) else (if j = 662 then 0x80001972467e1dc7a1a385e47965917b9c6 else 0)) else (if j < 665 then (if j = 664 then 0x8000194a667260d749a084649931887e1d6 else 0) else (if j = 665 then 0x800019526c7e60f7c5468363797d9c7a9d2 else 0))) else (if j < 668 then (if j < 667 then (if j = 666 then 0x800019427f7d9d4709a584e5d95982775d8 else 0) else (if j = 667 then 0x8000195aa17560a6698f84e5892d78791eb else 0)) else (if j < 710 then (if j = 668 then 0x8000188e8b79234765617ee459418d7f1e0 else 0) else (if j = 710 then 0x803ff884f59a5f5922447ddb88ea2ad489a else 0))))) else (if j < 770 then (if j < 764 then (if j < 762 then (if j < 719 then (if j = 711 then 0x803ff76f0049a2d98d6ec8d888514865e67 else 0) else (if j = 719 then 0x8039175001e4ef559e395e1ccb179950d1e else 0)) else (if j < 763 then (if j = 762 then 0x8000193a099b54cb391fc0185ac59d535d6 else 0) else (if j = 763 then 0x803fca83ca006418b129c65708b14f62674 else 0))) else (if j < 768 then (if j < 765 then (if j = 764 then 0x80342b4367006258598fab18b895aa6b24c else 0) else (if j = 765 then 0x802fdbc7450064a7a995a1da987db76f638 else 0)) else (if j < 769 then (if j = 768 then 0x803ff7ef483b61aa0137cb98b82d4064273 else 0) else (if j = 769 then 0x803ff9674e1b9fe99989c71608a1706226a else 0)))) else (if j < 774 then (if j < 772 then (if j < 771 then (if j = 770 then 0x803ff7fb04415d5aad7bcc177805666366f else 0) else (if j = 771 then 0x803ff66b064662ea6d7dd15927f94c65a4f else 0)) else (if j < 773 then (if j = 772 then 0x803e2923920062b9bd8ac998588d635fe54 else 0) else (if j = 773 then 0x803ff7fb4c2d9dfaf565d05818015c6126a else 0))) else (if j < 776 then (if j < 775 then (if j = 774 then 0x803ff60af6569fcb555ed1d997914b65a65 else 0) else (if j = 775 then 0x803ff87b5d28e558ed53cd17b8594c69a4c else 0)) else (if j < 777 then (if j = 776 then 0x803ff9c772139eda195fcc1608396e66a63 else 0) else (if j = 777 then 0x803ffab7b407e3093903c8964849596c263 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 142 oHint uHint (142+k)) 640 1 := by
  decide +kernel


theorem checked : Rows 142 143 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row142

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
