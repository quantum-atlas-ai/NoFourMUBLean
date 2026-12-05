import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row190

private def oHint (j : Nat) : Nat := (if j < 755 then (if j < 744 then (if j < 742 then (if j = 741 then 0x5654b77b6d8798c2b6636c2523f90f7efff else 0) else (if j < 743 then (if j = 742 then 0x5d53679b428718e26a9861e59429287dfff else 0) else (if j = 743 then 0x5913577f6c8c59428a53682573dd1182fff else 0))) else (if j < 753 then (if j < 752 then (if j = 744 then 0x5893b7e3568558820a986764c411237e7ff else 0) else (if j = 752 then 0x5c5386f3668d19e306516566b4050e7f7ff else 0)) else (if j < 754 then (if j = 753 then 0x5b9356bb85905b135e0a6626d3fd00827ff else 0) else (if j = 754 then 0x5e92e5ff85955a339a26652873dd027f3ff else 0)))) else (if j < 759 then (if j < 757 then (if j < 756 then (if j = 755 then 0x63d1e6e34b94d8f2d26e5c2803f5227f3ff else 0) else (if j = 756 then 0x62d1e6536294da42ee5e5fa903d90e7ebff else 0)) else (if j < 758 then (if j = 757 then 0x5b1326c37d9218d30245696753b10580bff else 0) else (if j = 758 then 0x5b93677f4f8ad7227a9d66e623e1237cbff else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x5f12471f578e98628a856467b3bd147f7ff else 0) else (if j = 760 then 0x62d1f64778951b6376165da874090b813ff else 0)) else (if j < 762 then (if j = 761 then 0x5f12162b9c97dbc399e263e883ccf983bff else 0) else (if j = 762 then 0x67d0f59b88995a04120f59aa33dd127fbff else 0)))))

private def uHint (j : Nat) : Nat := (if j < 319 then (if j < 289 then (if j < 281 then (if j < 254 then (if j < 202 then (if j = 195 then 0x803ff45aaac2185965597d6644199681709 else 0) else (if j < 242 then (if j = 202 then 0x803ff48688e190ba4533806723e5987e702 else 0) else (if j = 242 then 0x80001e7ca463a195da9aa45926c21a83203 else 0))) else (if j < 268 then (if j < 266 then (if j = 254 then 0x80001f404259e386be99a4d806c62183a08 else 0) else (if j = 266 then 0x803ff602d9ab9a19350975e6b445887eb2e else 0)) else (if j < 269 then (if j = 268 then 0x803ff536afc8d489f11c7928b3d57284b1a else 0) else (if j = 269 then 0x803ff66287b5954a2d2c7ce7c43d777c71b else 0)))) else (if j < 285 then (if j < 283 then (if j = 281 then 0x800015014ea8e278ca725da21871b3cc56d else 0) else (if j < 284 then (if j = 283 then 0x80001631db93e05666a86be418e182c6d40 else 0) else (if j = 284 then 0x800014f9bdabeb55f62768a5f92970c7128 else 0))) else (if j < 287 then (if j < 286 then (if j = 285 then 0x80001639c9a52ba4e62469e4a90d82c0d48 else 0) else (if j = 286 then 0x803ff3baa2ef527ae4d47d6793998384718 else 0)) else (if j < 288 then (if j = 287 then 0x803ff4e647d352fb0d40812873c9688470a else 0) else (if j = 288 then 0x803ff44aa2d657ea50e17ee5a3f5927db25 else 0))))) else (if j < 312 then (if j < 292 then (if j < 290 then (if j = 289 then 0x803ff54a70f18e3b2ccb81a713d98e7a719 else 0) else (if j < 291 then (if j = 290 then 0x803ff6726fc8928b14e67c6923e5598032a else 0) else (if j = 291 then 0x8000168da097a4166e8068e3e8f189c5947 else 0))) else (if j < 310 then (if j < 306 then (if j = 292 then 0x803c0ffd866a56886d4aede079316046575 else 0) else (if j = 306 then 0x802eb6ba0a76401e36e89524e6590b9ea48 else 0)) else (if j < 311 then (if j = 310 then 0x8000151a089f269749fc6c26091d78c591b else 0) else (if j = 311 then 0x8000156a14955c8b6d996162c885bcc954c else 0)))) else (if j < 315 then (if j < 313 then (if j = 312 then 0x800014d5daab68c731ee6765e9397bc7120 else 0) else (if j < 314 then (if j = 313 then 0x800a247e7b90a34fd4016d219875d7b795d else 0) else (if j = 314 then 0x8003b4d6799066de98016ae368ddd2b8132 else 0))) else (if j < 317 then (if j < 316 then (if j = 315 then 0x800e9462908b611ffc227061f85ddbae56f else 0) else (if j = 316 then 0x800015b64094293bcc7c6a22e909e2b5930 else 0)) else (if j < 318 then (if j = 317 then 0x800014da4c99a9ace04668e3193dddba517 else 0) else (if j = 318 then 0x8006a43e7393281ecc016be2e8f1d9b6d30 else 0)))))) else (if j < 636 then (if j < 608 then (if j < 330 then (if j < 324 then (if j = 319 then 0x8001044e8c8ea83e98016a64b915ceb9511 else 0) else (if j < 329 then (if j = 324 then 0x800014664b99e8ec48956a63895de2b7908 else 0) else (if j = 329 then 0x8009f4da7f8e673e88016de338c9d8b0148 else 0))) else (if j < 481 then (if j < 440 then (if j = 330 then 0x800013ee6e99e8fde02a68243961d9bb8fc else 0) else (if j = 440 then 0x803ff66ddac21ab486b2a620f2f94ccb226 else 0)) else (if j < 594 then (if j = 481 then 0x803775a528a599664fb265164655f3603ff else 0) else (if j = 594 then 0x800017453f9797474f48809868b1f45bae9 else 0)))) else (if j < 611 then (if j < 609 then (if j = 608 then 0x800018d6297bdf5871a29a2429495e88581 else 0) else (if j < 610 then (if j = 609 then 0x800019aa0d70a1a899889f2489195a89d71 else 0) else (if j = 610 then 0x800018d653879a47d1bf9962d9696884d93 else 0))) else (if j < 615 then (if j < 612 then (if j = 611 then 0x8000194644791cc851a69c23d92d658857e else 0) else (if j = 612 then 0x800018ba2c8e19790594992229615b8a59a else 0)) else (if j < 616 then (if j = 615 then 0x800019f268859a37498f9d6369356083992 else 0) else (if j = 616 then 0x800019c6327f5ee8555c9da469254d88587 else 0))))) else (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0x800018a67b7c23166da07f2738d95591dc1 else 0) else (if j < 638 then (if j = 637 then 0x8000191663866006e18680e6f925618f1aa else 0) else (if j = 638 then 0x800018fa946f27574d2a7b2598c585935bc else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x8000186e796aa8b78d53796548a582995b9 else 0) else (if j = 640 then 0x8000195e5177e27841427ca579059294d94 else 0)) else (if j < 642 then (if j = 641 then 0x8000186a3e7de2e7a9977ca618f57297da1 else 0) else (if j = 642 then 0x800019024d7e5e568def82a848e14b90dac else 0)))) else (if j < 707 then (if j < 644 then (if j = 643 then 0x8000190e26861e57a9b080a6b9296e93590 else 0) else (if j < 645 then (if j = 644 then 0x8000197a40875a0676068668e919478c99c else 0) else (if j = 645 then 0x8000197a7a74a0c689a9812768bd628e9be else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x800018267789dfd5f1dd802899053e8e1c0 else 0) else (if j = 708 then 0x800018fa4a9058f6bdf882e8d93d548a59d else 0)) else (if j < 751 then (if j = 709 then 0x800017fe3f899e16c606802849094b91da7 else 0) else (if j = 751 then 0x80301dac017fee85a240639bd93b2276d62 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 190 oHint uHint (190+k)) 592 1 := by
  decide +kernel


theorem checked : Rows 190 191 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row190

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
