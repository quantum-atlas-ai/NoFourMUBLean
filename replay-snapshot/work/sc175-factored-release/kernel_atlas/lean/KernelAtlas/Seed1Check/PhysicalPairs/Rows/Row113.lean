import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row113

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x4f69a885ddd0a9a5e0bc37d888fbff579f1 else 0) else (if j < 405 then (if j = 404 then 0x50aaf87df1d6a98594a8331a28bbff569fe else 0) else (if j = 405 then 0x4c29d8b9d4d5276620bd32d8c91fff53a06 else 0))) else (if j < 407 then (if j = 406 then 0x4ceae8d5dcdae8a588a92b5aa90fff52a0d else 0) else (if j < 408 then (if j = 407 then 0x4ce998e9c8d469e5b4b331194957ff545f4 else 0) else (if j = 408 then 0x4aa88911b1d2683600d03397d987ff549f4 else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x4f699885d2d9a6f5dcd1345ab8d3ff521fa else 0) else (if j < 411 then (if j = 410 then 0x50ab2875ebdfa71590b82e1cb893ff5020b else 0) else (if j = 411 then 0x4ba928e5b8de25c5e8d62e5ab92bff4f205 else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x4a6818ddb3d9648668e33558d93bff509ff else 0) else (if j = 413 then 0x46a7f96192dc64f644db2d5879bfff4fa05 else 0)) else (if j < 415 then (if j = 414 then 0x4b6848c9b4d766e65ccc35195943ff509f6 else 0) else (if j = 415 then 0x4daa38a1d6db6955b4a42edc190bff4e5fb else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x3223a9948a393574dfa48b0e0263ff23fc1 else 0) else (if j < 660 then (if j = 659 then 0x5511c78371700ef58698216846da1e447ff else 0) else (if j = 660 then 0x5a5137ff726250d586921f2ab6be1640bff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x5d90f7c3506f4f5506c723a9466a0b4a3ff else 0) else (if j = 662 then 0x4f11f7a38a74cd84caa817a6e74a2e487ff else 0)) else (if j < 664 then (if j = 663 then 0x5511878f6e770c74fec621a746ca134bfff else 0) else (if j = 664 then 0x5451c7d77c6c0f74f2a61aa8c7161f44bff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x5190a7c7936e4e754a8112e8a7224442fff else 0) else (if j < 667 then (if j = 666 then 0x525097f78d6e4c4536a414a9371e3143bff else 0) else (if j = 667 then 0x5410782396648f34e69d112a873e303ffff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x598fe7bf77698f859a8e1aaa96b22a413ff else 0) else (if j = 669 then 0x5ad067ab5a770d846ee71fa816920e4f7ff else 0)) else (if j < 671 then (if j = 670 then 0x4cd00777638c0ec1ef2309a8a7da3544bff else 0) else (if j = 671 then 0x60cf370b3872d2f3cb141c6c460223463ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 276 then (if j < 153 then (if j < 139 then (if j < 134 then (if j < 130 then (if j < 129 then (if j = 128 then 0x8000181299771a1ac5357963167e4370649 else 0) else (if j = 129 then 0x800017be8b8b9b99ed2579e3069a3c73a39 else 0)) else (if j < 133 then (if j = 130 then 0x8000177e6d7f5b19b19b796416c23d6ca3b else 0) else (if j = 133 then 0x800017c6338957a7825c7fa449457c64261 else 0))) else (if j < 136 then (if j < 135 then (if j = 134 then 0x800018c65e9657064614816478e99965651 else 0) else (if j = 135 then 0x80001786838f91d80a3f7c6519997761a5e else 0)) else (if j < 137 then (if j = 136 then 0x8000164e557fd5a982617be4f9d95863266 else 0) else (if j < 138 then (if j = 137 then 0x800016fa259858c80a2c7d63b9b16d67a5b else 0) else (if j = 138 then 0x8000178682a15566fe007b6479798168253 else 0))))) else (if j < 147 then (if j < 144 then (if j < 140 then (if j = 139 then 0x800013ba9446260a8a663aa8a3aa9ba2e7a else 0) else (if j = 140 then 0x80001496bc53e579e6033ae88422849da87 else 0)) else (if j < 145 then (if j = 144 then 0x8000156e7a49e1b9a2873fa7d42e7fa266e else 0) else (if j < 146 then (if j = 145 then 0x800016165142e3b886cb41e7b43a7fa3260 else 0) else (if j = 146 then 0x800014ea865f63a9064c42277442739e682 else 0)))) else (if j < 149 then (if j < 148 then (if j = 147 then 0x800014da3f5525f972814267340e87a0a73 else 0) else (if j = 148 then 0x800014468a526888ce653da833de8c9f683 else 0)) else (if j < 150 then (if j = 149 then 0x80001646665c63287a4d456724b66b9be6e else 0) else (if j < 152 then (if j = 150 then 0x8000162a2e5d6308269f4fe7a4866e9d63f else 0) else (if j = 152 then 0x8000185e7584dad9615d7de386ce366ca36 else 0)))))) else (if j < 191 then (if j < 160 then (if j < 155 then (if j < 154 then (if j = 153 then 0x8000181e8a9457b8299c7c25472e1a64e43 else 0) else (if j = 154 then 0x80001902858915d799d68026174e0d5d649 else 0)) else (if j < 156 then (if j = 155 then 0x8000188a52949af79da780e497322167a26 else 0) else (if j < 157 then (if j = 156 then 0x8000199e43869595ce72836767b6015563a else 0) else (if j = 157 then 0x80001912537bd8171e3280666756125ce3e else 0)))) else (if j < 162 then (if j < 161 then (if j = 160 then 0x8000184696825788adad7ba5c6fa1a6424f else 0) else (if j = 161 then 0x800018ca5b855be7e5a98224b6fe2268e28 else 0)) else (if j < 189 then (if j = 162 then 0x80001892628c5816d2167ee6c7660d5da3b else 0) else (if j < 190 then (if j = 189 then 0x800017c25f809578b62c7f64d9717962e57 else 0) else (if j = 190 then 0x800017a69295125861f27c64e9a97b64250 else 0))))) else (if j < 231 then (if j < 193 then (if j < 192 then (if j = 191 then 0x8000163a2a8fd9995e1b7c6409f55968659 else 0) else (if j = 192 then 0x800017ce728d9797421a7ea529198266656 else 0)) else (if j < 194 then (if j = 193 then 0x8000160a7797d5a8c21e7e2579f15e6723f else 0) else (if j < 229 then (if j = 194 then 0x80001752838a56c8bde57f25697d7366e44 else 0) else (if j = 229 then 0x80001c3694479cd94926789b549e22c1e14 else 0)))) else (if j < 272 then (if j < 232 then (if j = 231 then 0x80001b0ac638a1d9851c729bd47626c3222 else 0) else (if j = 232 then 0x80001bbe8251a248d0f6791bb48a3dbde04 else 0)) else (if j < 273 then (if j = 272 then 0x800018315f9dc2dd669b955679f8e67ceee else 0) else (if j < 274 then (if j = 273 then 0x8005b75db396801e9a788ed7b981237c6d8 else 0) else (if j = 274 then 0x8000196d6f92cfd9da799656f9910a832bf else 0))))))) else (if j < 561 then (if j < 538 then (if j < 308 then (if j < 280 then (if j < 277 then (if j = 276 then 0x800017e16c9d806e4e90945669dce87e2f3 else 0) else (if j = 277 then 0x80001949829049bb9a6c975639790182ed5 else 0)) else (if j < 291 then (if j = 280 then 0x800018e582950f6afe3e931759891283abe else 0) else (if j = 291 then 0x80001a0d669018b8ae249757992d1a8a2a0 else 0))) else (if j < 397 then (if j < 378 then (if j = 308 then 0x8000e6e59e97801f1e858dd69991067eefb else 0) else (if j = 378 then 0x8036a9354b551cf6d78f5417d72586793ff else 0)) else (if j < 510 then (if j = 397 then 0x803ff5f952926a6a4dad2086dc364fa4714 else 0) else (if j < 537 then (if j = 510 then 0x803ffb48e5ac0d7b69efa2de646ee258a2a else 0) else (if j = 537 then 0x80001763058e52e8b5894695a909bf9472c else 0))))) else (if j < 555 then (if j < 540 then (if j < 539 then (if j = 538 then 0x800016cabd8a987889b84b16e8f5b99231d else 0) else (if j = 539 then 0x800016beb99b99d7d99145d7492dc292714 else 0)) else (if j < 542 then (if j = 540 then 0x800016671f9f9697a5723f96b959be91332 else 0) else (if j < 554 then (if j = 542 then 0x80001606d29b9c37ad8943d84945bc8ef1c else 0) else (if j = 554 then 0x800016db2b881439117245161901b893739 else 0)))) else (if j < 558 then (if j < 557 then (if j = 555 then 0x8000167f7599d33859363c16694dbc91f45 else 0) else (if j = 557 then 0x800015bb279093e8c9b04495f90db094b3d else 0)) else (if j < 559 then (if j = 558 then 0x8000159b2fa158d7c1623c978965b790738 else 0) else (if j < 560 then (if j = 559 then 0x8000152afe925948a9a944176919b092b30 else 0) else (if j = 560 then 0x8000161b378816c9296742570909b29273d else 0)))))) else (if j < 617 then (if j < 612 then (if j < 609 then (if j < 608 then (if j = 561 then 0x80001696f08b96590d8d46d668f5b896328 else 0) else (if j = 608 then 0x800016f62198a45809777d5f9a260862df5 else 0)) else (if j < 610 then (if j = 609 then 0x80001865ea8e6537dd7981de99fa076060a else 0) else (if j < 611 then (if j = 610 then 0x8000175e66a09f4699a17c5e4a2dfe65a0e else 0) else (if j = 611 then 0x800017da4093e07771947f9eea05fe6360a else 0)))) else (if j < 614 then (if j < 613 then (if j = 612 then 0x8000169630a41fd8fd5a7ca09a49f9629ef else 0) else (if j = 613 then 0x8000174677b81af74551799eea71f462e13 else 0)) else (if j < 615 then (if j = 614 then 0x8000186a71a9da16e56e7d9e6a31f161625 else 0) else (if j < 616 then (if j = 615 then 0x8000191a7aa21e3539817edd1a120061630 else 0) else (if j = 616 then 0x8000183a2ba0e387752b7ddf3a2e0a5ce0e else 0))))) else (if j < 703 then (if j < 672 then (if j < 658 then (if j = 617 then 0x800018d2149065e61592881e09f610605f4 else 0) else (if j = 658 then 0x8000173d5946ab8b8e1e7f5f54cf5085d73 else 0)) else (if j < 674 then (if j = 672 then 0x800017fd848563687622515308f21aa4e9a else 0) else (if j < 676 then (if j = 674 then 0x8000188d6b9d6346fe185311692625a4e93 else 0) else (if j = 676 then 0x80001831528ee20846454f51e8d619a9ea6 else 0)))) else (if j < 706 then (if j < 705 then (if j = 703 then 0x8037f51a516a182e11bb7b9285adb3ffdcf else 0) else (if j = 705 then 0x8038b8320d4818fd61dd7fd255cd9bffdd2 else 0)) else (if j < 745 then (if j = 706 then 0x8038aca92b409d5be1db845315b57cffdd8 else 0) else (if j < 747 then (if j = 745 then 0x8037b88d776a191d31e07dd305a1a3ffdcf else 0) else (if j = 747 then 0x8038ae644c4ddbdbd22f8393a5b982ffdc9 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 113 oHint uHint (113+k)) 656 14 := by
  decide +kernel


theorem checked : Rows 113 114 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row113

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
