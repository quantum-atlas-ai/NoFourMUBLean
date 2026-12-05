import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row130

private def oHint (j : Nat) : Nat := (if j < 325 then (if j < 204 then (if j < 197 then (if j < 151 then (if j < 143 then (if j = 142 then 0x4a5e9a888f5d5f5c2277a0234965f0c0801 else 0) else (if j = 143 then 0x4c1e1a787b5d21dbae879aa3098dffc0401 else 0)) else (if j < 196 then (if j = 151 then 0x4bdd7a90695f5fcc52809fa34975f7be401 else 0) else (if j = 196 then 0x4a5ebae496625e0bea689da32985f0c1c01 else 0))) else (if j < 199 then (if j < 198 then (if j = 197 then 0x4adefa2c8661a0bbde819d243941e8c4001 else 0) else (if j = 198 then 0x4b9d1ac4a561600b267698237989f8c3c01 else 0)) else (if j < 200 then (if j = 199 then 0x4d5d7a607e63e2bb16859523999201c3001 else 0) else (if j < 201 then (if j = 200 then 0x4c1dda10665f224bf6949ce4194df1c1c01 else 0) else (if j = 201 then 0x4d5c5afc9d5be11afe8295e259ca10c0401 else 0))))) else (if j < 320 then (if j < 206 then (if j < 205 then (if j = 204 then 0x4d9d2aac615e222b9a8f97e2f9ae06bfc01 else 0) else (if j = 205 then 0x4b9cfb10955dde4bd6739d2289a9febf001 else 0)) else (if j < 316 then (if j = 206 then 0x4addba9879649fabf6729fa3b95de9c1801 else 0) else (if j < 319 then (if j = 316 then 0x87afc937183968a679963ab1838e24ffce8 else 0) else (if j = 319 then 0x8d31578b4c3ba48a2d1e35f2037a22ffcff else 0)))) else (if j < 322 then (if j < 321 then (if j = 320 then 0x9032287f4131e7f6d1b13431731649ffcfc else 0) else (if j = 321 then 0x8ab0d91f2a31a735ede53770232e49ffcfe else 0)) else (if j < 323 then (if j = 322 then 0x8b714867333ea2067e063befc2da41ffd11 else 0) else (if j < 324 then (if j = 323 then 0x8b31388b293a64d771ae352fd3363dffd17 else 0) else (if j = 324 then 0x8a3177a32e461d9819fd3eafd2fa2cffd14 else 0)))))) else (if j < 419 then (if j < 330 then (if j < 327 then (if j < 326 then (if j = 325 then 0x9334282f512f25b705da2df032b664ffd28 else 0) else (if j = 326 then 0x9172d8735833a4f63dee31eec27e73ffd2c else 0)) else (if j < 328 then (if j = 327 then 0x8a31e7af4143dcb786263e2e029246ffd33 else 0) else (if j = 328 then 0x8bb277bb3b42dcd8020c38af02ba3bffd3a else 0))) else (if j < 416 then (if j < 331 then (if j = 330 then 0x877176a73550959acde141afc31614ffd20 else 0) else (if j = 331 then 0x8cb2b82b4236a20759f2326dc2be5effd41 else 0)) else (if j < 417 then (if j = 416 then 0x923497db6a30a2370a0833ee124a7dffd32 else 0) else (if j < 418 then (if j = 417 then 0x9235075b643cdd378630366f02225effd44 else 0) else (if j = 418 then 0x8bf386ff5636ddea39b136ef631a42ffd1e else 0))))) else (if j < 778 then (if j < 421 then (if j < 420 then (if j = 419 then 0x8732573736445958f2273f2d72d239ffd36 else 0) else (if j = 420 then 0xa03716536f496109f15a23ebd19ecdffd74 else 0)) else (if j < 766 then (if j = 421 then 0x9a77a59b8845985c257f2a2bd1baa8ffd7e else 0) else (if j < 767 then (if j = 766 then 0xb27080069e74ee48a28d4424deb6cf125e3 else 0) else (if j = 767 then 0xb1b050069a76edd9027643a6fe4ac917dcd else 0)))) else (if j < 780 then (if j < 779 then (if j = 778 then 0xabf1c00695866e885e594423cebee81cdae else 0) else (if j = 779 then 0xb1f00006a172ec888eb045e7ee52a414de4 else 0)) else (if j < 781 then (if j = 780 then 0xa870a006868c2dc86a5a46a5ee4ecd2499b else 0) else (if j < 782 then (if j = 781 then 0xb1727006b078ae787a7138a6af4edb121c3 else 0) else (if j = 782 then 0xafb110069e7d6cf89a7f3ba99ebebb199ae else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 465 then (if j < 301 then (if j < 282 then (if j < 274 then (if j < 272 then (if j = 229 then 0x80374997ff48d955cd6e583c04d56ec312f else 0) else (if j < 273 then (if j = 272 then 0x800284f159a709c8afff72d218e67551f28 else 0) else (if j = 273 then 0x8004552588a6839957ff755368be6d56b09 else 0))) else (if j < 275 then (if j = 274 then 0x800016797496968607a1759228fa724f71f else 0) else (if j < 278 then (if j = 275 then 0x800015bd699d12f69fd6759199067a4bf2c else 0) else (if j = 278 then 0x8000162955941b35cba6759199067d49b2f else 0)))) else (if j < 296 then (if j < 294 then (if j = 282 then 0x800016d97091df25035a761278fe744f312 else 0) else (if j < 295 then (if j = 294 then 0x80001a6e5f98e9a2217f93e6764631771a3 else 0) else (if j = 295 then 0x80001a124399ef92bd2694e5360237759c1 else 0))) else (if j < 298 then (if j < 297 then (if j = 296 then 0x800019fa6ea333c144f6942645ba38765bf else 0) else (if j = 297 then 0x800019d67ea5f09274c99266564a33741b2 else 0)) else (if j < 299 then (if j = 298 then 0x8000197e559e278415568ea5b69e3577da9 else 0) else (if j = 299 then 0x800019c661961f04c1b78e26b6d2347998c else 0))))) else (if j < 400 then (if j < 332 then (if j < 303 then (if j = 301 then 0x8000199e4f94e8d349988ee62642367a9ab else 0) else (if j < 304 then (if j = 303 then 0x80001a1a4c892713a1af91a6364634795a4 else 0) else (if j = 304 then 0x800019ea8a972ba32d1791e756463275da0 else 0))) else (if j < 378 then (if j = 332 then 0x800019e66691e6f491459226469233755a0 else 0) else (if j < 399 then (if j = 378 then 0x800018dd5a84a8a6623d741898929296198 else 0) else (if j = 399 then 0x8000199f05556925fd258d9786ea65602b5 else 0)))) else (if j < 458 then (if j < 401 then (if j = 400 then 0x800018eb24532d95452689d68716765e6bb else 0) else (if j < 415 then (if j = 401 then 0x800019c71e42eaa6a90c8e57f6d6635e6b7 else 0) else (if j = 415 then 0x803ffbc1488ea1851a34baa2350e0897548 else 0))) else (if j < 463 then (if j < 462 then (if j = 458 then 0x800019e59c4de4d7768b9016052a18a7a61 else 0) else (if j = 462 then 0x800018cdd64d6116bb028dd58509faad27e else 0)) else (if j < 464 then (if j = 463 then 0x80001821d2611c770b188d1694e5e1b0a82 else 0) else (if j = 464 then 0x80001891b75562379ac88c56054203a8e77 else 0)))))) else (if j < 499 then (if j < 492 then (if j < 489 then (if j < 487 then (if j = 465 then 0x80001851b3591ef73f168d1574f1edaca95 else 0) else (if j < 488 then (if j = 487 then 0x803ff845caf96176ec7b9815a352b069322 else 0) else (if j = 488 then 0x803ff8ae21dfe4662c6f975393dec55e738 else 0))) else (if j < 490 then (if j = 489 then 0x803ff93db7e1a1d7cc719655639ea464f37 else 0) else (if j < 491 then (if j = 490 then 0x803ff821a5eb6617f4549c93e392b56332f else 0) else (if j = 491 then 0x803ff7e5fbd5a78714819154a3c2a269f3a else 0)))) else (if j < 495 then (if j < 493 then (if j = 492 then 0x803ff8ce11c564a628dc92145402b663331 else 0) else (if j < 494 then (if j = 493 then 0x803ff8c1d1cae5d760a99b1303fac25cf32 else 0) else (if j = 494 then 0x803ff79daddae566dcfc93d5a37aa46ff17 else 0))) else (if j < 497 then (if j < 496 then (if j = 495 then 0x803ff6cddde2e83670ce97942396b86af1a else 0) else (if j = 496 then 0x803ff7a5b3eaa42654ee9c944376c966b0d else 0)) else (if j < 498 then (if j = 497 then 0x803ff7aa28c2e9b5e0d89692542acb5fb2f else 0) else (if j = 498 then 0x803ff81d6acd6878a4b397d483be9a6932d else 0))))) else (if j < 636 then (if j < 502 then (if j < 500 then (if j = 499 then 0x803ff7d141e0e5884ce79cd4f37aac69f10 else 0) else (if j < 501 then (if j = 500 then 0x803ff681c5caeb76e905931443baa17131d else 0) else (if j = 501 then 0x803ff6eda7cd2b67b8cd9bd2a3deba64f23 else 0))) else (if j < 509 then (if j < 508 then (if j = 502 then 0x803ff789a8c4a896a53a9953a3e6bf6770b else 0) else (if j = 508 then 0x800018d9b5589e37deda8dd62509f3aea74 else 0)) else (if j < 551 then (if j = 509 then 0x8000190d884de19832db8e55051e00a9e86 else 0) else (if j = 551 then 0x80001775faa16418cd323ce749722cc44fd else 0)))) else (if j < 644 then (if j < 637 then (if j = 636 then 0x8000184a888c5cf4f629652758996193621 else 0) else (if j < 642 then (if j = 637 then 0x800018926e9c58053e315ee6f8d96898613 else 0) else (if j = 642 then 0x800018425d9459454e5b61a698b56c95620 else 0))) else (if j < 707 then (if j < 645 then (if j = 644 then 0x800018924da513c53a745b2638ed6f9961d else 0) else (if j = 645 then 0x8000190a9985dbc4f218692798855f8e629 else 0)) else (if j < 708 then (if j = 707 then 0x800017ae729d9944d2665de738dd6398217 else 0) else (if j = 708 then 0x800017ee4ab01065869854a66945789c209 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 130 oHint uHint (130+k)) 640 13 := by
  decide +kernel


theorem checked : Rows 130 131 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row130

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
