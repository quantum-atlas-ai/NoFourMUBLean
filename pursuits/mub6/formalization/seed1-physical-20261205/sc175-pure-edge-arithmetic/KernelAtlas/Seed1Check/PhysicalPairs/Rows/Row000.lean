import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row000

private def oHint (j : Nat) : Nat := (if j < 491 then (if j < 213 then (if j < 210 then (if j < 208 then (if j = 207 then 0x6c0563c3966cc0991b873fba624d964bbff else 0) else (if j < 209 then (if j = 208 then 0x6c05d44f826743b88f7e35bb929579547ff else 0) else (if j = 209 then 0x7146d3ab8878c018e37b50792229bd48bbf else 0))) else (if j < 211 then (if j = 210 then 0x7083b3a7aa6f401847a93e3e01c19548ffb else 0) else (if j < 212 then (if j = 211 then 0x744383f77867c288e7993e3b5271ab427ff else 0) else (if j = 212 then 0x7842f3cb8366c4182bb42e7f2295844a3ff else 0)))) else (if j < 487 then (if j < 214 then (if j = 213 then 0x7ac453df8974c01823ad4a3c71e1cc413c3 else 0) else (if j < 292 then (if j = 214 then 0x8302445f7e63006803e72dfe42a9be3e7ff else 0) else (if j = 292 then 0x870014079f5dc4a817a63fff5261e0267f7 else 0))) else (if j < 489 then (if j < 488 then (if j = 487 then 0xb95c184974ffe3b614cc2698ca4b3372e47 else 0) else (if j = 488 then 0xb71ba8017dffe31658cd2c173a433977e30 else 0)) else (if j < 490 then (if j = 489 then 0xb95d381967ffe2e648e3261929f3387364f else 0) else (if j = 490 then 0xbadcb81d4bffe616a8b428d7aa633f72240 else 0))))) else (if j < 497 then (if j < 494 then (if j < 492 then (if j = 491 then 0xb8dd277570ffe46694d82b97d9f34e72a3c else 0) else (if j < 493 then (if j = 492 then 0xb95d37c16affe1d6390b28d809f34a78232 else 0) else (if j = 493 then 0xbb9d98094affe46668e52597ba4f4476a3a else 0))) else (if j < 495 then (if j = 494 then 0xbd1dd7c54dffe426410124d8aa1f5271e3e else 0) else (if j < 496 then (if j = 495 then 0xbc1cd7a555ffe5b684d729d72a77517262c else 0) else (if j = 496 then 0xbe5c784546ffe4c62ce524578abb457522c else 0)))) else (if j < 500 then (if j < 498 then (if j = 497 then 0xba9cb77d58ffe486ace72d161a5f5677e1a else 0) else (if j < 499 then (if j = 498 then 0xbc5ef7992fffe5f6b8ed275899f3516fa4b else 0) else (if j = 499 then 0xbf9e480d1dffe64678ef22989a5b4d70646 else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0xbdde87213cffe666c4f62a174a1f6a6fe2f else 0) else (if j = 501 then 0xbe5e278527ffe776e0d92916ba735c71e2f else 0)) else (if j < 510 then (if j = 502 then 0xbf9e67b922ffe4f6851225d77a575e75a26 else 0) else (if j = 510 then 0xcd2933c68324fb4ca518006e42cf85cc9b3 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 325 then (if j < 248 then (if j < 168 then (if j < 135 then (if j < 42 then (if j < 32 then (if j = 28 then 0x800016f6517a5d172a6c47e799ed2b8f284 else 0) else (if j = 32 then 0x8000161a7e825cc60aa23fa86a85138fa88 else 0)) else (if j < 95 then (if j = 42 then 0x8000145e6ea7d0d9926a4f2bd945088de75 else 0) else (if j < 133 then (if j = 95 then 0x8000166e71526ff9ed325263fc79689a181 else 0) else (if j = 133 then 0x8036b62d6853209ffdb7401779e991eadd5 else 0)))) else (if j < 165 then (if j < 136 then (if j = 135 then 0x8036264da7561beffdb0405739b599e95e3 else 0) else (if j < 137 then (if j = 136 then 0x8035c5dd974a9ebffddf4597a9a199e31e5 else 0) else (if j = 137 then 0x803745f9445fe10ffdae42d789918eed9d7 else 0))) else (if j < 166 then (if j = 165 then 0x800018fce07062e916ac48a576122498a7e else 0) else (if j < 167 then (if j = 166 then 0x800017417c5a6559729842a4e656309b676 else 0) else (if j = 167 then 0x80001575a96de57a6a5346a4365a3a9fa58 else 0))))) else (if j < 242 then (if j < 191 then (if j < 189 then (if j = 168 then 0x8000144a2d50a7aa82644263b67a4aa1a4e else 0) else (if j < 190 then (if j = 189 then 0x8035f6d99a49de3ffda742d779d992e51e3 else 0) else (if j = 190 then 0x803686e1a5599b5ffd874217099591ea9e9 else 0))) else (if j < 193 then (if j = 191 then 0x803726115756a0effdbd46d779798ee91e0 else 0) else (if j < 194 then (if j = 193 then 0x803715c18c5bddbffdba4896f91d99ebde2 else 0) else (if j = 194 then 0x8036b6eda04d9daffd964696a9818fe99e8 else 0)))) else (if j < 245 then (if j < 243 then (if j = 242 then 0x80001b1c7a7622979ed44ae5f6021f92e8e else 0) else (if j < 244 then (if j = 243 then 0x800017997571e3392a5f49e4e67a2799264 else 0) else (if j = 244 then 0x8000174d447465190a8547a4d6563098671 else 0))) else (if j < 246 then (if j = 245 then 0x800019b9265d22d86aae45a5965a219727e else 0) else (if j < 247 then (if j = 246 then 0x800016660a4726b9767741e4569e3a9ce5f else 0) else (if j = 247 then 0x80001699a863e6d9526044a476863c9aa61 else 0)))))) else (if j < 278 then (if j < 256 then (if j < 252 then (if j < 250 then (if j = 248 then 0x80001496086826aa463847e3c68a489ea43 else 0) else (if j = 250 then 0x800016b1c2546699f25a4224867a3a9f25d else 0)) else (if j < 254 then (if j = 252 then 0x800018b4cc72a6196a80472556223099a73 else 0) else (if j < 255 then (if j = 254 then 0x80001a745a6a65c8d6cb4525c5f62e9728b else 0) else (if j = 255 then 0x80001960e95e66b93a8942e57642319a675 else 0)))) else (if j < 261 then (if j < 258 then (if j = 256 then 0x80001d003f6061d76b02486675f21d92a95 else 0) else (if j < 259 then (if j = 258 then 0x80001b447753e668aed24125d61a2f97a8b else 0) else (if j = 259 then 0x800019d51464e4d7aaaa4ce635d23191680 else 0))) else (if j < 262 then (if j = 261 then 0x800018ed924a6598ba7f42a516962c99a6e else 0) else (if j < 263 then (if j = 262 then 0x8000167a0446e8c98a534864962a559aa4e else 0) else (if j = 263 then 0x80001ce89a422577a2dd4466461e2893e8b else 0))))) else (if j < 311 then (if j < 284 then (if j < 279 then (if j = 278 then 0x800017163888112b6dfb6a2599a1639f9b1 else 0) else (if j < 283 then (if j = 279 then 0x8000177e3394938a7dca6825f9f5619c5ac else 0) else (if j = 283 then 0x80001882647e903ae5cc6aa679c1499f1b4 else 0))) else (if j < 291 then (if j = 284 then 0x800017ca218fda39c1a06d25c9c966981b5 else 0) else (if j < 310 then (if j = 291 then 0x800018da2d83950aa19d6d65c9c1489e9ba else 0) else (if j = 310 then 0x800017da6f7f50fc0d916aa7299d459c9c1 else 0)))) else (if j < 321 then (if j < 312 then (if j = 311 then 0x800019d6757dc6fe252f76e838a14fa05a4 else 0) else (if j < 320 then (if j = 312 then 0x800017aa3b91141ba5716be699ad529b1b9 else 0) else (if j = 320 then 0x803f43c65c80549ffd6b9c11692a9054a4a else 0))) else (if j < 322 then (if j = 321 then 0x803ff52df7895acd59949b12e94a8053643 else 0) else (if j < 323 then (if j = 322 then 0x803ff3ddf197579ead929f5209129454236 else 0) else (if j = 323 then 0x803dc55a359352effcfa98d398aaa153a45 else 0))))))) else (if j < 598 then (if j < 512 then (if j < 368 then (if j < 327 then (if j < 326 then (if j = 325 then 0x803ff4966d884fdf517b9591094aaf57638 else 0) else (if j = 326 then 0x803ff561f596970c1dde9992494a9b58e23 else 0)) else (if j < 331 then (if j = 327 then 0x803ff3bdd3a6158e71ac9cd2391aab5661a else 0) else (if j < 366 then (if j = 331 then 0x803ff5aa069f526db57b9412e926bb56221 else 0) else (if j = 366 then 0x80001901be575e7a1a3a7c96e8b5a5a024c else 0)))) else (if j < 397 then (if j < 369 then (if j = 368 then 0x800018c99e581f69ea63791708f5989f25b else 0) else (if j < 370 then (if j = 369 then 0x800019dd62565df97a977897c93d799ba6b else 0) else (if j = 370 then 0x800019e52b635ee90aa6765919456c99a74 else 0))) else (if j < 416 then (if j = 397 then 0x803ff3fe43779b593edac3e057aa426f502 else 0) else (if j < 511 then (if j = 416 then 0x803ff3be229495ad0200969159caa55aa0d else 0) else (if j = 511 then 0x803cf893625da20006e22f7d36896475698 else 0))))) else (if j < 518 then (if j < 515 then (if j < 513 then (if j = 512 then 0x803e869fc0596f42b9903d3ff619626d678 else 0) else (if j < 514 then (if j = 513 then 0x803bc9bf165c514007f029ba76a57578ab2 else 0) else (if j = 514 then 0x8037599ef06acd409fff35b4f6a9937cea9 else 0))) else (if j < 516 then (if j = 515 then 0x8036e9baec5c9b9007773874f6d98e7c69c else 0) else (if j < 517 then (if j = 516 then 0x803ce90f4248667006f1307c468d6a74e9f else 0) else (if j = 517 then 0x8038b9670356e430070434f826b17a796a3 else 0)))) else (if j < 589 then (if j < 519 then (if j = 518 then 0x8039d86b4462aae006683c79a671757768b else 0) else (if j < 536 then (if j = 519 then 0x803739faf35f13a007d433b3d6bd967eeb4 else 0) else (if j = 536 then 0x803ff3970fc82114d1a818a7ed89887ce41 else 0))) else (if j < 596 then (if j = 589 then 0x8037a89ede78054307ff38b706898c7829c else 0) else (if j < 597 then (if j = 596 then 0x8036f922f669da30077539b6369d867ba9c else 0) else (if j = 597 then 0x8038e8e3055fa10007313af8265d7f7929b else 0)))))) else (if j < 681 then (if j < 674 then (if j < 631 then (if j < 630 then (if j = 598 then 0x803969eae15c11307fff2f36668d8d7c6bc else 0) else (if j = 630 then 0x8000188a4e526234c6f8876ab5320e59678 else 0)) else (if j < 672 then (if j = 631 then 0x80001986513a2635ce958bea95421654a6e else 0) else (if j < 673 then (if j = 672 then 0x8000186ae64395f832873a9f0d8d1498e4e else 0) else (if j = 673 then 0x80001b16da321b668a4840604db10e9163a else 0)))) else (if j < 678 then (if j < 676 then (if j = 674 then 0x80001896ee5016475e75391fcda10c9824b else 0) else (if j < 677 then (if j = 676 then 0x80001726de5952a8a2a0341ebd89129d25f else 0) else (if j = 677 then 0x8000198ef23ed5775288365fcdf10297650 else 0))) else (if j < 679 then (if j = 678 then 0x80001cc6af219d661e4742606da9138e238 else 0) else (if j < 680 then (if j = 679 then 0x8000199aaf4218e7b66b3d1fad711a94e49 else 0) else (if j = 680 then 0x80001b1ec0315776f28638202de90793e4d else 0))))) else (if j < 710 then (if j < 684 then (if j < 682 then (if j = 681 then 0x800019b6bf4dd956d25a3be06d891493e46 else 0) else (if j < 683 then (if j = 682 then 0x8000176a9d67d6b83a743a5f5d192499654 else 0) else (if j = 683 then 0x800017aed06293a7da8c331fbd990e9aa5c else 0))) else (if j < 685 then (if j = 684 then 0x80001dc2621a5d66466742604d811c8da3e else 0) else (if j < 687 then (if j = 685 then 0x800018329d5ad5b82e8636df7d611a98e59 else 0) else (if j = 687 then 0x800016968279d438928d351f2cfd279ce64 else 0)))) else (if j < 715 then (if j < 713 then (if j = 710 then 0x803ff8f537b26057a5cc29a75d39b265e50 else 0) else (if j < 714 then (if j = 713 then 0x80001c1e7c3cdb15da6c3c60fda5138fa44 else 0) else (if j = 714 then 0x8002affe130da1756e544d60acd93d8762c else 0))) else (if j < 716 then (if j = 715 then 0x8000183a8a65d3e7fa9732201d791598e62 else 0) else (if j < 718 then (if j = 716 then 0x8000198272559797be7539600d592295a4e else 0) else (if j = 718 then 0x80001a723c535887468939e08d412293252 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 0 oHint uHint (0+k)) 768 15 := by
  decide +kernel


theorem checked : Rows 0 1 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row000

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
