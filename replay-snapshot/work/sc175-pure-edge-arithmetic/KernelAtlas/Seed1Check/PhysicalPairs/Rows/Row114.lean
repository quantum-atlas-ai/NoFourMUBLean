import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row114

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x502b0869c2d2eb15c0c82f5a39cfff4dde9 else 0) else (if j < 405 then (if j = 404 then 0x50ac186dd3d7eb4580ad29db3997ff4edf8 else 0) else (if j = 405 then 0x4c6b3899b8d6a92604c629da3a03ff4a5ff else 0))) else (if j < 407 then (if j = 406 then 0x4cac28c1bddc2ac570ae211bb9f7ff4ae09 else 0) else (if j < 408 then (if j = 407 then 0x4dab38c1aad6eb9588c2279b3a2fff4a1ee else 0) else (if j = 408 then 0x4bea38e196d4e9b5d4e02b1a0a5bff495eb else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x4f6ab875b5db2895ccd82bdbf9abff495f4 else 0) else (if j < 411 then (if j = 410 then 0x4fac0871cce0291588b7249d4977ff49e08 else 0) else (if j = 411 then 0x4b2a68d599df2795d8db255bfa0fff46200 else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x4aa968c596dae61654ec2d5a5a17ff469f7 else 0) else (if j = 413 then 0x46e9893974de26a628e8249a5aa3ff449fc else 0)) else (if j < 415 then (if j = 414 then 0x4ba9d8a597d9a8663cd92c5b2a1fff45df0 else 0) else (if j = 415 then 0x4cab8889b6ddab9598a623dd19efff459ff else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x2be18a486b2fb8348fa48dcc82eff311fff else 0) else (if j < 660 then (if j = 659 then 0x575247df76724df5de6d2b26f6fa15407ff else 0) else (if j = 660 then 0x5e91887b7363cf85f266296966aa0b3f7ff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x6151483b51708e05729d2d2816560248bff else 0) else (if j = 662 then 0x5012a7e794774ce51e7a21a5b7922640fff else 0)) else (if j < 664 then (if j = 663 then 0x565237db74794b95529d2aa607020c467ff else 0) else (if j = 664 then 0x57524833806e0e855a7825a7772a1440bff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x531158139c708de5a64f1de7675e393bbff else 0) else (if j < 667 then (if j = 666 then 0x5311583b9570cbe586741ee7e76a293c7ff else 0) else (if j = 667 then 0x56d1287f9766ce85566a1d69275a223b3ff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x5cd078337a6b4e96025d256936be1f3dbff else 0) else (if j = 669 then 0x5d91080f5b78cc54debc2966d69e074bfff else 0)) else (if j < 671 then (if j = 670 then 0x525137e7608a0eb2dad91aa717c61d41bff else 0) else (if j = 671 then 0x669007a3347192947ad22a2a65ee06487ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 194 then (if j < 153 then (if j < 138 then (if j < 134 then (if j < 130 then (if j < 129 then (if j = 128 then 0x8000180a83789b1acd3774a4568691709f7 else 0) else (if j = 129 then 0x800017ae738d9cb9ed2a74e456a68c73de3 else 0)) else (if j < 133 then (if j = 130 then 0x8000177658819c09b59a74e586ba8e6c5e8 else 0) else (if j = 133 then 0x8000182a3d8816f7625181a748b9d95ba12 else 0))) else (if j < 136 then (if j < 135 then (if j = 134 then 0x8000191e6a9696761e0582a7b869f55be03 else 0) else (if j = 135 then 0x800017e68f8f5107ea307ea86909d657e0e else 0)) else (if j < 137 then (if j = 136 then 0x800016b6607d94e96a587ee8193db95aa13 else 0) else (if j = 137 then 0x800017623197d817e21e7fe6f91dce5e209 else 0)))) else (if j < 147 then (if j < 145 then (if j < 144 then (if j = 138 then 0x800017e690a194c6d1ed7d67f8ede25de00 else 0) else (if j = 144 then 0x8000157679446229da833c2a3426d39be1e else 0)) else (if j < 146 then (if j = 145 then 0x8000161e513d2448c2c73e2a242ed49c612 else 0) else (if j = 146 then 0x800014fa845ae3e93a4a3f29943ec498633 else 0))) else (if j < 150 then (if j < 149 then (if j = 147 then 0x800014e23c4fe679ae7e3ee9940ad99a225 else 0) else (if j = 149 then 0x8000165265582388aa4a42a934aeb896225 else 0)) else (if j < 152 then (if j = 150 then 0x800016322d59a38856994ca8b482919aa25 else 0) else (if j = 152 then 0x8000185a5d86dbd95d6179a506ce866c1e1 else 0))))) else (if j < 161 then (if j < 157 then (if j < 155 then (if j < 154 then (if j = 153 then 0x80001816739618c81da37826b72e69649ee else 0) else (if j = 154 then 0x800019066f8a96b785de7ca797465b5c9f7 else 0)) else (if j < 156 then (if j = 155 then 0x800018823a969be795ae7d26372a7366dcf else 0) else (if j = 156 then 0x800019ae2d885635ae7c80e9179a4e539e9 else 0))) else (if j < 159 then (if j < 158 then (if j = 157 then 0x8000191e407dd8c70a387d68073e615b9ed else 0) else (if j = 158 then 0x8000180a2a8d1c9835cd79e6170283681d4 else 0)) else (if j < 160 then (if j = 159 then 0x800018b25d769958c9d77e6676ee5d645f9 else 0) else (if j = 160 then 0x8000184282841878a1b277a716f266641ff else 0)))) else (if j < 189 then (if j < 163 then (if j < 162 then (if j = 161 then 0x800018ca46871cc7d9ad7e6646ee72685d4 else 0) else (if j = 162 then 0x800018924d8e58e6ba1c7ba857525c5cde9 else 0)) else (if j < 164 then (if j = 163 then 0x8000188a0b909c069a2f7ea7774e66615ce else 0) else (if j = 164 then 0x8000194234919ad65df784e747564c611d2 else 0))) else (if j < 191 then (if j < 190 then (if j = 189 then 0x8000181a6b7f94b8962181e818ddd759a05 else 0) else (if j = 190 then 0x800017fea19551883de37f287919dc599fc else 0)) else (if j < 192 then (if j = 191 then 0x8000169e378e98d93a0e7fa74955ba5f605 else 0) else (if j < 193 then (if j = 192 then 0x8000182a7e8d56f7220b80686891e05d605 else 0) else (if j = 193 then 0x8000166e859754e89e0e80683955a95f606 else 0))))))) else (if j < 588 then (if j < 516 then (if j < 232 then (if j < 229 then (if j < 207 then (if j = 194 then 0x800017aa918a55f899d7816898e9ca5ddfb else 0) else (if j = 207 then 0x80355905564f38b725dc581e45a7ff7c55e else 0)) else (if j < 231 then (if j = 229 then 0x80001c727d511d7901107cde24ceb3b556c else 0) else (if j = 231 then 0x80001b5aae40e269510476de749eb3b817e else 0))) else (if j < 510 then (if j < 397 then (if j = 232 then 0x80001c0e675a22e898df7d5e84aeccb215d else 0) else (if j = 397 then 0x803ff5a9429ca99a01c928c93caecb92e78 else 0)) else (if j < 512 then (if j = 510 then 0x803ffb30f0ac0ceb26019d5fd513164e1f8 else 0) else (if j = 512 then 0x800017f67c5a60fe807099278616cc798ee else 0)))) else (if j < 557 then (if j < 540 then (if j < 517 then (if j = 516 then 0x800018c26650254bc4e59b66862ab7800ec else 0) else (if j = 517 then 0x80001972455b259aa8f19d25b61ea581902 else 0)) else (if j < 555 then (if j = 540 then 0x8000169b039fd807897048993989fa86eca else 0) else (if j = 555 then 0x800016a7579b54c839344498b991f8872de else 0))) else (if j < 560 then (if j < 558 then (if j = 557 then 0x800015fb0a9255a899aa4d587945ef89ad3 else 0) else (if j = 558 then 0x800015d314a21a27a95f45d9d9a1f585ad0 else 0)) else (if j < 586 then (if j = 560 then 0x800016431b8b1848f5634a994951f0876d7 else 0) else (if j < 587 then (if j = 586 then 0x8001f76a70675daffc3e97e655fed47ccf6 else 0) else (if j = 587 then 0x800e66ca3580927ffcee8b63a6e28a7a16f else 0)))))) else (if j < 614 then (if j < 610 then (if j < 608 then (if j < 591 then (if j = 588 then 0x800577426d671a7ffc7f9466263ec979d0f else 0) else (if j = 591 then 0x8000185a6060e28df4619b6695eacc7d0f1 else 0)) else (if j < 609 then (if j = 608 then 0x800016861f97a5a8756b7e64ea165859d75 else 0) else (if j = 609 then 0x80001801e68d6668456c82e3a9f25556d8e else 0))) else (if j < 612 then (if j < 611 then (if j = 610 then 0x800016f6629f60c709937d238a1a4f5d18e else 0) else (if j = 611 then 0x800017763c9261d7e188806419f24d5ad8c else 0)) else (if j < 613 then (if j = 612 then 0x800016362ba22169654e7da5ea2e4a5a16f else 0) else (if j = 613 then 0x800016ee71b71c67a9417a642a56475a991 else 0)))) else (if j < 658 then (if j < 616 then (if j < 615 then (if j = 614 then 0x800018226ba89b47515d7e638a1a44595a4 else 0) else (if j = 615 then 0x800018c676a19f859d707fa22a0a4d58db4 else 0)) else (if j < 617 then (if j = 616 then 0x800017de26a064e7d91b7f247a225853d8f else 0) else (if j = 617 then 0x8000187a118fe716758288e219fa365a1a2 else 0))) else (if j < 676 then (if j < 674 then (if j = 658 then 0x800016d95d3f2dac26097ba104b79a7d942 else 0) else (if j = 674 then 0x800018e557a42366b60a5b93993e9396a15 else 0)) else (if j < 703 then (if j = 676 then 0x8000189144952237f234581418f28a9aa25 else 0) else (if j < 705 then (if j = 703 then 0x803904de4071d6ce49c6791485723fffd3c else 0) else (if j = 705 then 0x8039e8a5ce51175d75f47e14958a33ffd2e else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 114 oHint uHint (114+k)) 656 13 := by
  decide +kernel


theorem checked : Rows 114 115 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row114

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
