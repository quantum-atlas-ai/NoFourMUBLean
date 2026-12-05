import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row372

private def oHint (j : Nat) : Nat := (if j < 416 then (if j < 407 then (if j < 404 then (if j = 403 then 0xc654e1ceb84b7ff7eda148b5b63aaf47e2b else 0) else (if j < 405 then (if j = 404 then 0xc715620eac507ff7a59e4436e642a44563b else 0) else (if j = 405 then 0xc656d1dac6513ff7a98b4b36f60eb646e15 else 0))) else (if j < 409 then (if j < 408 then (if j = 407 then 0xc795b1f2c850bff7958a4635b5dad94f604 else 0) else (if j = 408 then 0xc65651f6da4c7ff7b17f4ab5b5e6ea4f5df else 0)) else (if j < 414 then (if j = 409 then 0xc6d7a2e6ad46fff7e97845754686ba4522b else 0) else (if j = 414 then 0xcb17a22ec74c3ff8057048757602ca46a29 else 0)))) else (if j < 419 then (if j < 417 then (if j = 416 then 0x2ceb0c453a6c0edf5943c49437654bffc87 else 0) else (if j < 418 then (if j = 417 then 0x34e9bc2961724d5efd39b71427756cffc9b else 0) else (if j = 418 then 0x3d676bed63778d1d7997ab55c7ad5bffcb3 else 0))) else (if j < 587 then (if j < 584 then (if j = 419 then 0x38e86bf94e75105e4d4ab216f73d5fffc9c else 0) else (if j = 584 then 0x8a2c534687bd401ce670366b4a19cf9f9a5 else 0)) else (if j < 724 then (if j = 587 then 0x8e2a84ea54af801a13263c6b3991cfa31a4 else 0) else (if j = 724 then 0x6e6e552f27435b88beae6adb08cbfe9bc01 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 497 then (if j < 432 then (if j < 423 then (if j < 386 then (if j < 385 then (if j = 384 then 0x8000187e354135b34a6f61e565d39b80513 else 0) else (if j = 385 then 0x800018ba444df123ae50696525eb5c7d53d else 0)) else (if j < 397 then (if j = 386 then 0x800017f2504970c44e676425a5fb737f526 else 0) else (if j = 397 then 0x800019ea8850ae878cf392a675567bc2076 else 0))) else (if j < 427 then (if j < 425 then (if j = 423 then 0x803fff86bf262067250ff7d4f5a72c4c502 else 0) else (if j = 425 then 0x803fffaa7f23e0a80912f11635e32a554d8 else 0)) else (if j < 430 then (if j = 427 then 0x803fbffdf645dd47994cf79705831c5d4ba else 0) else (if j = 430 then 0x803f2ffdea399ee81d50f157d5cb245f0a3 else 0)))) else (if j < 467 then (if j < 435 then (if j < 434 then (if j = 432 then 0x803dfffdb6435ac8f169ec1885e32f6388c else 0) else (if j = 434 then 0x803e1ffd8e471ad841aaedd8a5eb136788f else 0)) else (if j < 466 then (if j = 435 then 0x803caffd544bdb18c1ace69a0617216bc6a else 0) else (if j = 466 then 0x800017fe505331b3267763e565d76e81d31 else 0))) else (if j < 473 then (if j < 470 then (if j = 467 then 0x800017fa2d522ff446756564c6076880d32 else 0) else (if j = 470 then 0x8000179a5554ad447e7965a566134d80141 else 0)) else (if j < 488 then (if j = 473 then 0x800017323e51f0646e8560e546038383119 else 0) else (if j = 488 then 0x8036e653ff69d724da1d6bf9b61e47814e2 else 0))))) else (if j < 674 then (if j < 670 then (if j < 619 then (if j < 519 then (if j = 497 then 0x8035c687ff6658549a1c6d38865641888cb else 0) else (if j = 519 then 0x80001c558f5c5e840707a69af5faec8493b else 0)) else (if j < 623 then (if j = 619 then 0x800019928056aec3f5e37fe9753a1379225 else 0) else (if j = 623 then 0x800018ba444ff2a47e0e7a28b56dfc84a26 else 0))) else (if j < 672 then (if j < 671 then (if j = 670 then 0x80001a09d76c2ce7315998d64566e26c250 else 0) else (if j = 671 then 0x800018b1df4a3bb7513e9954151b2b63262 else 0)) else (if j < 673 then (if j = 672 then 0x8000130ff63f2357ea0e925f767f12499eb else 0) else (if j = 673 then 0x800014bfdc3c66a6fdd395de564f0f48205 else 0)))) else (if j < 679 then (if j < 676 then (if j < 675 then (if j = 674 then 0x800012a7bc6423c721fb929e068f1b485f9 else 0) else (if j = 675 then 0x8000134f7767a4a759ec931e669f1245e00 else 0)) else (if j < 677 then (if j = 676 then 0x8000123772702167e223905de6ef0f4a1ef else 0) else (if j = 677 then 0x800013cf6164a347360e93dcf6b30b4a203 else 0))) else (if j < 682 then (if j < 681 then (if j = 679 then 0x8000146b2865a4276a02945d56c7014820a else 0) else (if j = 681 then 0x8000145ac68be4067e0e959bb6d70844a1f else 0)) else (if j < 683 then (if j = 682 then 0x800012eadb93e3273611929ca70f0c43a0e else 0) else (if j < 744 then (if j = 683 then 0x8000134ac09ca1e6aa2a939b67170843a1f else 0) else (if j = 744 then 0x80001755868ce7f8c1c572d70886546ca9f else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 372 oHint uHint (372+k)) 400 11 := by
  decide +kernel


theorem checked : Rows 372 373 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row372

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
