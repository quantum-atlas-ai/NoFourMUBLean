import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row017

private def oHint (j : Nat) : Nat := (if j < 636 then (if j < 391 then (if j < 382 then (if j < 380 then (if j = 379 then 0x61c90311b8fc1fb1d717173ff68af326251 else 0) else (if j < 381 then (if j = 380 then 0x5ec92329ddfc1f820ae416bff657052aa3d else 0) else (if j = 381 then 0x67ca23e9f8f3a160ceea1ebff656c334e37 else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x6f09d38201eadc225b1224bff69aa42be54 else 0) else (if j = 383 then 0x6549a38e19f61f419ec71dfff63ee53222a else 0)) else (if j < 390 then (if j = 389 then 0x598af279a1ffdeb34afe1bfb76cb4222e34 else 0) else (if j = 390 then 0x5b090265b5ffddf37eed1abd66b34d2061d else 0)))) else (if j < 394 then (if j < 392 then (if j = 391 then 0x5ccaa2d1ebffe131a6dd1b7d7677272c221 else 0) else (if j < 393 then (if j = 392 then 0x5a0be221b9ffe0f316e823b936f762271fe else 0) else (if j = 393 then 0x58cb4321baffe3923ab01d7a96c3652e9ec else 0))) else (if j < 396 then (if j < 395 then (if j = 394 then 0x64c7f2f59cf7ded2b72319fff6e7002023a else 0) else (if j = 395 then 0x638952b9b3ffe0c18b271c3e76d3142362c else 0)) else (if j < 397 then (if j = 396 then 0x62883211e7fe9b13171e1afff6a3121be46 else 0) else (if j = 397 then 0x5ec8635e27ee60c23ea71b3ff66b232a60c else 0))))) else (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0x532c1cea6667841a6e006dad800645906cd else 0) else (if j < 638 then (if j = 637 then 0x4e69ec7e6e75801a262f65ece026548aaf7 else 0) else (if j = 638 then 0x5eaf6dc66d5648fb9173822b30060da0297 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x572ded5e7d56086ad5b3736d10062e976b6 else 0) else (if j = 640 then 0x50eb6d06896a80faf9dd6c6bb0064590aeb else 0)) else (if j < 642 then (if j = 641 then 0x49695c4676728039ba575d6de006628770e else 0) else (if j = 642 then 0x4c28ebf272764019b265612d006a6285efd else 0)))) else (if j < 707 then (if j < 645 then (if j < 644 then (if j = 643 then 0x4be69b62737f0019427f5ceb90f66382711 else 0) else (if j = 644 then 0x4e25fb12778280191e8b5eaad16a6280703 else 0)) else (if j < 654 then (if j = 645 then 0x56ad3d127662443af9da766c20063a936be else 0) else (if j = 654 then 0x40d3134dbddfe2b5b65b1712aa7db2883ff else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x4ee97c424c76c019f663666d702e5a8dad9 else 0) else (if j = 708 then 0x51a47aa66586001926a46269d1d65b842e5 else 0)) else (if j < 710 then (if j = 709 then 0x4ca63b165080801922b35e2c30fa6585af4 else 0) else (if j = 710 then 0x4562d83a9b8c8016939050ed416e6c77b33 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 201 then (if j < 143 then (if j < 117 then (if j < 70 then (if j < 58 then (if j = 57 then 0x800017725798dd064e0087dde90deb68a2f else 0) else (if j < 69 then (if j = 58 then 0x800017de578d9e2689f3839e18f5f365a48 else 0) else (if j = 69 then 0x800015ea52cf51f999696025550ee4a0587 else 0))) else (if j < 82 then (if j < 71 then (if j = 70 then 0x8000160619cd96da312c66a424d6eaa2580 else 0) else (if j = 71 then 0x8000151e49ca9549d1766224f522e1a297a else 0)) else (if j < 116 then (if j = 82 then 0x8034d53634ffd685fd95771bae156059229 else 0) else (if j = 116 then 0x803ff61796339e366a822b33b0dee0a0a61 else 0)))) else (if j < 127 then (if j < 119 then (if j < 118 then (if j = 117 then 0x803ff41751405c08f6932ff350b6e3a1a54 else 0) else (if j = 118 then 0x803ff54b601f9e181ad12ff3613ed7a0244 else 0)) else (if j < 120 then (if j = 119 then 0x803ff41b923a2287ca503431f0f2cda0665 else 0) else (if j = 120 then 0x803ff5aba53be2a7f5c52d7240a2dda2679 else 0))) else (if j < 140 then (if j < 139 then (if j = 127 then 0x803ff417761aa828c65237b0e16ac0a1a51 else 0) else (if j = 139 then 0x800017ae34851b99c1a47de46636697edcf else 0)) else (if j < 142 then (if j = 140 then 0x8000184a628a59c975697fa4964e517d5dd else 0) else (if j = 142 then 0x8000176e4f9995b76a367665f945a860250 else 0))))) else (if j < 163 then (if j < 151 then (if j < 144 then (if j = 143 then 0x8000169a378f15f89a6473e60989995da60 else 0) else (if j < 146 then (if j = 144 then 0x800018865183d70909ce7fe596825671de9 else 0) else (if j = 146 then 0x800018164f9318a88db57fe576a250759d9 else 0))) else (if j < 158 then (if j < 157 then (if j = 151 then 0x800017ba1e9355f80a4678655959aa5e251 else 0) else (if j = 157 then 0x800016124447e1d896dd51e7e46a82aadf2 else 0)) else (if j < 162 then (if j = 158 then 0x800015024759a429368a5227942a92a81ff else 0) else (if j = 162 then 0x800015565f59a2c87ea15267e43a84a7e04 else 0)))) else (if j < 196 then (if j < 167 then (if j < 165 then (if j = 163 then 0x800015aa225ae3f82ac656e7345e7aa7dfe else 0) else (if j = 165 then 0x8000198e6b41dd87f25062a6544e609d622 else 0)) else (if j < 168 then (if j = 167 then 0x8000188a85495ea84a3164e4e452619fe22 else 0) else (if j = 168 then 0x8000190ed1251f77ce66686533ba63a2629 else 0))) else (if j < 199 then (if j < 197 then (if j = 196 then 0x800016de799e11e8821273e649a59e6024a else 0) else (if j = 197 then 0x800015fe48a1193832127225c9999564e53 else 0)) else (if j < 200 then (if j = 199 then 0x8000154a47949779c22e706619e18562259 else 0) else (if j = 200 then 0x8000164a0e94dae8b2367425498d9462e5b else 0)))))) else (if j < 264 then (if j < 243 then (if j < 221 then (if j < 204 then (if j = 201 then 0x800016fa6f8653493a397526e96d9d5de4e else 0) else (if j < 205 then (if j = 204 then 0x800016461f84958a16687365c9d18f5ba63 else 0) else (if j = 205 then 0x800017c2679052087a2678266959aa5d646 else 0))) else (if j < 227 then (if j < 222 then (if j = 221 then 0x80001922af58e1d87169755dc47262b91e6 else 0) else (if j = 222 then 0x8000197ec048a478d13f735e24566cbc9d9 else 0)) else (if j < 242 then (if j = 227 then 0x80001b5ac76099289126831e046e42bcdbf else 0) else (if j = 242 then 0x80001a0e3d4fdfd6ee426126949a6299220 else 0)))) else (if j < 251 then (if j < 247 then (if j < 244 then (if j = 243 then 0x8000199aa644de874a206465a452559da2e else 0) else (if j = 244 then 0x8000190e8a4aa0a70a366425d462639b624 else 0)) else (if j < 249 then (if j = 247 then 0x80001a469a36a2b6762a65256442609e626 else 0) else (if j = 249 then 0x800019eaf32f5e16b24269e5a3d24c9fa3a else 0))) else (if j < 254 then (if j < 252 then (if j = 251 then 0x80001743353ede775e3b76a5d3da2aa2e18 else 0) else (if j = 252 then 0x80001a1a1b4b6267c2145fe534c6659ea16 else 0)) else (if j < 259 then (if j = 254 then 0x80001aee0239a1e77e575fa674766f9d613 else 0) else (if j = 259 then 0x80001b8a5339e185c2546867447e459ae16 else 0))))) else (if j < 569 then (if j < 523 then (if j < 520 then (if j < 292 then (if j = 264 then 0x80001ba2593ae025367c6fa8345e289de05 else 0) else (if j = 292 then 0x803ffcf18f86229a187020e3886a4d66741 else 0)) else (if j < 522 then (if j = 520 then 0x8030e3d7ff83d919592081f06829f163975 else 0) else (if j = 522 then 0x8032548bff849b4900e481b1785de16216d else 0))) else (if j < 525 then (if j < 524 then (if j = 523 then 0x803323c3ff80db69012181b2e85de561554 else 0) else (if j = 524 then 0x803393b7ff8fdc8860fd8132c835de62165 else 0)) else (if j < 526 then (if j = 525 then 0x8032a3cfff8718c8f5338231e855f261957 else 0) else (if j = 526 then 0x8035a47fff8add5818e480b42875d962945 else 0)))) else (if j < 592 then (if j < 587 then (if j < 574 then (if j = 569 then 0x800016230b991598dd723f19583e168eb05 else 0) else (if j = 574 then 0x800015fb0b9d5a47d9613f9ab88a0c86f04 else 0)) else (if j < 588 then (if j = 587 then 0x8006463a3f73665ff0018862159ede8ad4f else 0) else (if j = 588 then 0x8000170a285234dd2c3284a1749b4a9211d else 0))) else (if j < 682 then (if j < 678 then (if j = 592 then 0x80001831a269abb93d9d84dfe49f3195d3c else 0) else (if j = 678 then 0x8038d80b30005e5de16e86d2f65997fada9 else 0)) else (if j < 685 then (if j = 682 then 0x803942bb0b58571f09a980d355f9d1ffd82 else 0) else (if j = 685 then 0x8038f41ac55256ded5c17fd34609c7ffd8c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 17 oHint uHint (17+k)) 752 14 := by
  decide +kernel


theorem checked : Rows 17 18 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row017

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
