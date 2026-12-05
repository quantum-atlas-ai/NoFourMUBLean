import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row122

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x512b785de0cf2b45d4b3395718e7ff55e0c else 0) else (if j < 405 then (if j = 404 then 0x522ca859f2d4eb55909c3498689bff5661b else 0) else (if j = 405 then 0x4d6bb88dd6d3a92620b134570907ff52624 else 0))) else (if j < 407 then (if j = 406 then 0x4e2cc8b1dcd96aa5889a2c58b8f3ff52a2d else 0) else (if j < 408 then (if j = 407 then 0x4e6b88bdc9d32ba5aca83257c94bff52a11 else 0) else (if j = 408 then 0x4c6a88e1b4d129d5f8c734d6697fff52210 else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x50ab4861d4d82895e0c635d918bbff50e18 else 0) else (if j < 411 then (if j = 410 then 0x51acc851ebdde8f594a92f5ac86fff5062b else 0) else (if j = 411 then 0x4c6af8c5b7dca775ecc92f98f917ff4de25 else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x4ba9e8b9b4d7e6066cd836d7392bff4ea1d else 0) else (if j = 413 then 0x4729e93d91dbe6664cd12ed6b9b3ff4da24 else 0)) else (if j < 415 then (if j = 414 then 0x4c6a389db5d6687658c13617d93bff4e214 else 0) else (if j = 415 then 0x4e6c1875d7daab65b0932e5a790bff4c61d else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x30e649787739f6b4b3b38e4a81d7ff277ff else 0) else (if j < 660 then (if j = 659 then 0x5212877b7374cdf5c2862f25264e2549fff else 0) else (if j = 660 then 0x5891b80f71670f85ca802da7b60a1b477ff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x5b5187c75073ce4542b631a645ca1050bff else 0) else (if j = 662 then 0x4c12c79f8b798c750e962623a6ba374d3ff else 0)) else (if j < 664 then (if j = 663 then 0x525247876d7bcb3542b82f6426321b51fff else 0) else (if j = 664 then 0x525277df7b704e553a932965a672264abff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x4ed177c39472cd85966b226556824d47fff else 0) else (if j < 667 then (if j = 666 then 0x509148078b730ab5929124a5f65a3b49fff else 0) else (if j = 667 then 0x5351184392690db54e8621e776723646bff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x579087cf756e4e35e67a29e775fe31477ff else 0) else (if j = 669 then 0x589107af587b8c44bad72e2505ea1555fff else 0)) else (if j < 671 then (if j = 670 then 0x4c90f7ab60900d9262ff1b256732344afff else 0) else (if j = 671 then 0x608fe747337711d436f12c6915561e4ebff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 276 then (if j < 155 then (if j < 144 then (if j < 134 then (if j < 130 then (if j < 129 then (if j = 128 then 0x8000181a93741b4b211c8121753a7e7b22f else 0) else (if j = 129 then 0x800017c281895cda411081a1655e777ea1d else 0)) else (if j < 133 then (if j = 130 then 0x8000177a687d9c3a118080a2b5827a76a20 else 0) else (if j = 133 then 0x8000186639865806f6588b64e77dd467636 else 0))) else (if j < 136 then (if j < 135 then (if j = 134 then 0x80001952629417b5b20f8d652715f368229 else 0) else (if j = 135 then 0x80001822868d12777e378825c7c1d264633 else 0)) else (if j < 137 then (if j = 136 then 0x800016ee5b7c1609025c87a5a811b166a37 else 0) else (if j < 138 then (if j = 137 then 0x8000179e2c9599377625896477ddc86a62f else 0) else (if j = 138 then 0x80001822869ed64665f587e53795df6aa29 else 0))))) else (if j < 149 then (if j < 146 then (if j < 145 then (if j = 144 then 0x8000153278482249be8e496822babaa7a51 else 0) else (if j = 145 then 0x800015de4e40e448a2d34b6812cab9a8244 else 0)) else (if j < 147 then (if j = 146 then 0x800014aa845de41922554ba7a2c6ada4a64 else 0) else (if j = 147 then 0x800014963c532699968a4ba78292c1a6a57 else 0))) else (if j < 152 then (if j < 150 then (if j = 149 then 0x80001616645ae38892564e675356a2a1652 else 0) else (if j = 150 then 0x800015f22c5c23883ea753e7f3aa8aa1236 else 0)) else (if j < 153 then (if j = 152 then 0x8000185e6f829c19bd428562158e7276e19 else 0) else (if j < 154 then (if j = 153 then 0x8000181a829258f8758783a3d5f6556f625 else 0) else (if j = 154 then 0x800018fe80871707edbd8764d612496762c else 0)))))) else (if j < 189 then (if j < 159 then (if j < 157 then (if j < 156 then (if j = 155 then 0x800018824b931c37ed8f87e365fe5e71607 else 0) else (if j = 156 then 0x8000199e3d8596b60a5d89e6768a3d5de1b else 0)) else (if j < 158 then (if j = 157 then 0x8000190e517a591776178725661e5065e21 else 0) else (if j = 158 then 0x800018063b899cd891b184e355d66f7260b else 0))) else (if j < 161 then (if j < 160 then (if j = 159 then 0x800018b66c7299a925bb8664760a566b61c else 0) else (if j = 160 then 0x80001846918018a9099582e455be556e633 else 0)) else (if j < 162 then (if j = 161 then 0x800018ca57839d08418c892395c65e7260a else 0) else (if j < 164 then (if j = 162 then 0x8000188a5c8b19371a0085a5b6324a66e1d else 0) else (if j = 164 then 0x80001942438e9b46b1d88ce5166e3f691fb else 0))))) else (if j < 193 then (if j < 191 then (if j < 190 then (if j = 189 then 0x8000184e647e55e82a288b65a7a5d165a2b else 0) else (if j = 190 then 0x8000183298931307d1ea88a5b7cdd866624 else 0)) else (if j < 192 then (if j = 191 then 0x800016d6338cd9e8d2148864d829b36b62a else 0) else (if j = 192 then 0x80001866768b5836b2138aa5d745db6962b else 0))) else (if j < 207 then (if j < 194 then (if j = 193 then 0x800016a27d9516483a1387664861ad68e1d else 0) else (if j = 194 then 0x800017da8a8897482dde8a2647c9c868e1b else 0)) else (if j < 238 then (if j = 207 then 0x8035e8ad5e5039e71dd6631ad45fff85995 else 0) else (if j < 272 then (if j = 238 then 0x80001a92256add2815ba8c9c048e57bd19f else 0) else (if j = 272 then 0x8000186d6c9a45acc289999759411f81eb2 else 0))))))) else (if j < 608 then (if j < 555 then (if j < 510 then (if j < 378 then (if j < 277 then (if j = 276 then 0x80001825799a03adb672989739291f832b8 else 0) else (if j = 277 then 0x800019758b8d8c4b26579bd728cd348769d else 0)) else (if j < 397 then (if j = 378 then 0x8037093d44569c16d79c5dd556858882fff else 0) else (if j = 397 then 0x803ff5a55797a99a4db635c32b169cab2d8 else 0))) else (if j < 537 then (if j < 516 then (if j = 510 then 0x803ffb18f4adcdbaca08a29d3416fe5723e else 0) else (if j = 516 then 0x800018fe5753a49b6cf89ca515b29984928 else 0)) else (if j < 540 then (if j = 537 then 0x8000179aee8a92c8d99b5c5467f9de9bef3 else 0) else (if j < 554 then (if j = 540 then 0x800016ab079a9637dd8556155841dd98ef7 else 0) else (if j = 554 then 0x800017171384941931845ad4b7f5d69b2ff else 0))))) else (if j < 560 then (if j < 558 then (if j < 557 then (if j = 555 then 0x800016bf5d9552d8854b52d4a835db9ab0b else 0) else (if j = 557 then 0x800016030f8cd3d8edbe5a5497f9d09c703 else 0)) else (if j < 559 then (if j = 558 then 0x800015df179c5877f9755315f851d7986fd else 0) else (if j = 559 then 0x80001576e78e5918d1b75956180dd199ef4 else 0))) else (if j < 587 then (if j < 586 then (if j = 560 then 0x8000165720849699457957d57805d09ab04 else 0) else (if j = 586 then 0x800047aa6468dcbffc449b251562c481124 else 0)) else (if j < 588 then (if j = 587 then 0x800d76ee2b81d1affcf68da2c67a817d18c else 0) else (if j < 591 then (if j = 588 then 0x800417766268d9cffc829724f5aebb7dd3a else 0) else (if j = 591 then 0x800018965163a1fd9c779d25256eb18192a else 0)))))) else (if j < 617 then (if j < 612 then (if j < 610 then (if j < 609 then (if j = 608 then 0x800016f6239464c8117d86e0390a39691c3 else 0) else (if j = 609 then 0x80001865ee8aa5a7e17d8b1f18ee36665d9 else 0)) else (if j < 611 then (if j = 610 then 0x80001766659bdff6a9a5869eb906306c9dc else 0) else (if j = 611 then 0x800017de418fa1177d98895f68e62f69dd9 else 0))) else (if j < 614 then (if j < 613 then (if j = 612 then 0x8000169e319f608909608621491e2b691bd else 0) else (if j = 613 then 0x8000175275b2dba75557845f5932276a9e0 else 0)) else (if j < 615 then (if j = 614 then 0x800018766fa49ad6f572885eb8fe23691f2 else 0) else (if j < 616 then (if j = 615 then 0x80001922779d5ef54d85895d48f22f689ff else 0) else (if j = 616 then 0x800018422c9c64177d3187dfb90e3a639dc else 0))))) else (if j < 703 then (if j < 674 then (if j < 658 then (if j = 617 then 0x800018d6168ce64621948d9e595e28651d6 else 0) else (if j = 658 then 0x800017394b442cebc2167f5f34278c81973 else 0)) else (if j < 676 then (if j = 674 then 0x8000186967a3a2e702116411182e64a3e57 else 0) else (if j = 676 then 0x8000181d4f95a1b8323c611177d65ba8e69 else 0))) else (if j < 706 then (if j < 705 then (if j = 703 then 0x8037a52a456f97fdd1bf8652f47a00ffd9e else 0) else (if j = 705 then 0x80385871eb5098bd11e78b131485eeffd99 else 0)) else (if j < 745 then (if j = 706 then 0x80384d14ec4d9ceb79ed8fd40461d5ffd97 else 0) else (if j < 747 then (if j = 745 then 0x803748bd5a7218dce5e988d3a46df1ffd99 else 0) else (if j = 747 then 0x80383ee40d599b7b6e408ed4847dd5ffd8b else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 122 oHint uHint (122+k)) 656 5 := by
  decide +kernel


theorem checked : Rows 122 123 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row122

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
