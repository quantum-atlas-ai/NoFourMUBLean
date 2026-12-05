module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles96_5376_5631

def cell5376 : QuadraticCell :=
  ⟨96, ![20, 22, 34, 52, 55], ![123, 135, 207, 315, 333], 3272493/10^8, 228915318/10^8⟩
theorem cell5376_ok : cell5376.linearCheck = true ∨ cell5376.check = true :=
  Or.inr (by decide +kernel)

def cell5377 : QuadraticCell :=
  ⟨96, ![20, 22, 34, 53, 54], ![123, 135, 207, 321, 327], 3272493/10^8, 229030152/10^8⟩
theorem cell5377_ok : cell5377.linearCheck = true ∨ cell5377.check = true :=
  Or.inr (by decide +kernel)

def cell5378 : QuadraticCell :=
  ⟨96, ![20, 22, 34, 53, 55], ![123, 135, 207, 321, 333], 3272493/10^8, 222503289/10^8⟩
theorem cell5378_ok : cell5378.linearCheck = true ∨ cell5378.check = true :=
  Or.inl (by decide +kernel)

def cell5379 : QuadraticCell :=
  ⟨96, ![20, 22, 35, 52, 55], ![123, 135, 213, 315, 333], 3272493/10^8, 227740815/10^8⟩
theorem cell5379_ok : cell5379.linearCheck = true ∨ cell5379.check = true :=
  Or.inl (by decide +kernel)

def cell5380 : QuadraticCell :=
  ⟨96, ![20, 22, 35, 53, 54], ![123, 135, 213, 321, 327], 3272493/10^8, 227879518/10^8⟩
theorem cell5380_ok : cell5380.linearCheck = true ∨ cell5380.check = true :=
  Or.inl (by decide +kernel)

def cell5381 : QuadraticCell :=
  ⟨96, ![20, 22, 35, 53, 55], ![123, 135, 213, 321, 333], 3272493/10^8, 221368796/10^8⟩
theorem cell5381_ok : cell5381.linearCheck = true ∨ cell5381.check = true :=
  Or.inl (by decide +kernel)

def cell5382 : QuadraticCell :=
  ⟨96, ![20, 23, 32, 53, 55], ![123, 141, 195, 321, 333], 3272493/10^8, 227490695/10^8⟩
theorem cell5382_ok : cell5382.linearCheck = true ∨ cell5382.check = true :=
  Or.inl (by decide +kernel)

def cell5383 : QuadraticCell :=
  ⟨96, ![20, 23, 33, 52, 55], ![123, 141, 201, 315, 333], 3272493/10^8, 233405490/10^8⟩
theorem cell5383_ok : cell5383.linearCheck = true ∨ cell5383.check = true :=
  Or.inr (by decide +kernel)

def cell5384 : QuadraticCell :=
  ⟨96, ![20, 23, 33, 53, 54], ![123, 141, 201, 321, 327], 3272493/10^8, 233516460/10^8⟩
theorem cell5384_ok : cell5384.linearCheck = true ∨ cell5384.check = true :=
  Or.inr (by decide +kernel)

def cell5385 : QuadraticCell :=
  ⟨96, ![20, 23, 33, 53, 55], ![123, 141, 201, 321, 333], 3272493/10^8, 226987467/10^8⟩
theorem cell5385_ok : cell5385.linearCheck = true ∨ cell5385.check = true :=
  Or.inl (by decide +kernel)

def cell5386 : QuadraticCell :=
  ⟨96, ![20, 23, 34, 52, 55], ![123, 141, 207, 315, 333], 3272493/10^8, 232624192/10^8⟩
theorem cell5386_ok : cell5386.linearCheck = true ∨ cell5386.check = true :=
  Or.inr (by decide +kernel)

def cell5387 : QuadraticCell :=
  ⟨96, ![20, 23, 34, 53, 54], ![123, 141, 207, 321, 327], 3272493/10^8, 232758780/10^8⟩
theorem cell5387_ok : cell5387.linearCheck = true ∨ cell5387.check = true :=
  Or.inr (by decide +kernel)

def cell5388 : QuadraticCell :=
  ⟨96, ![20, 23, 34, 53, 55], ![123, 141, 207, 321, 333], 3272493/10^8, 226244848/10^8⟩
theorem cell5388_ok : cell5388.linearCheck = true ∨ cell5388.check = true :=
  Or.inl (by decide +kernel)

def cell5389 : QuadraticCell :=
  ⟨96, ![20, 23, 35, 52, 55], ![123, 141, 213, 315, 333], 3272493/10^8, 231599287/10^8⟩
theorem cell5389_ok : cell5389.linearCheck = true ∨ cell5389.check = true :=
  Or.inr (by decide +kernel)

def cell5390 : QuadraticCell :=
  ⟨96, ![20, 23, 35, 53, 54], ![123, 141, 213, 321, 327], 3272493/10^8, 231757357/10^8⟩
theorem cell5390_ok : cell5390.linearCheck = true ∨ cell5390.check = true :=
  Or.inr (by decide +kernel)

def cell5391 : QuadraticCell :=
  ⟨96, ![20, 23, 35, 53, 55], ![123, 141, 213, 321, 333], 3272493/10^8, 225263668/10^8⟩
theorem cell5391_ok : cell5391.linearCheck = true ∨ cell5391.check = true :=
  Or.inl (by decide +kernel)

def cell5392 : QuadraticCell :=
  ⟨96, ![21, 21, 26, 50, 50], ![129, 129, 159, 303, 303], 3272493/10^8, 275597940/10^8⟩
theorem cell5392_ok : cell5392.linearCheck = true ∨ cell5392.check = true :=
  Or.inl (by decide +kernel)

def cell5393 : QuadraticCell :=
  ⟨96, ![21, 21, 26, 50, 51], ![129, 129, 159, 303, 309], 3272493/10^8, 269089035/10^8⟩
theorem cell5393_ok : cell5393.linearCheck = true ∨ cell5393.check = true :=
  Or.inl (by decide +kernel)

def cell5394 : QuadraticCell :=
  ⟨96, ![21, 21, 26, 51, 51], ![129, 129, 159, 309, 309], 3272493/10^8, 262581865/10^8⟩
theorem cell5394_ok : cell5394.linearCheck = true ∨ cell5394.check = true :=
  Or.inl (by decide +kernel)

def cell5395 : QuadraticCell :=
  ⟨96, ![21, 21, 27, 50, 50], ![129, 129, 165, 303, 303], 3272493/10^8, 276341655/10^8⟩
theorem cell5395_ok : cell5395.linearCheck = true ∨ cell5395.check = true :=
  Or.inl (by decide +kernel)

def cell5396 : QuadraticCell :=
  ⟨96, ![21, 21, 27, 50, 51], ![129, 129, 165, 303, 309], 3272493/10^8, 269850689/10^8⟩
theorem cell5396_ok : cell5396.linearCheck = true ∨ cell5396.check = true :=
  Or.inl (by decide +kernel)

def cell5397 : QuadraticCell :=
  ⟨96, ![21, 21, 27, 51, 51], ![129, 129, 165, 309, 309], 3272493/10^8, 263362339/10^8⟩
theorem cell5397_ok : cell5397.linearCheck = true ∨ cell5397.check = true :=
  Or.inl (by decide +kernel)

def cell5398 : QuadraticCell :=
  ⟨96, ![21, 21, 28, 50, 50], ![129, 129, 171, 303, 303], 3272493/10^8, 276812559/10^8⟩
theorem cell5398_ok : cell5398.linearCheck = true ∨ cell5398.check = true :=
  Or.inl (by decide +kernel)

def cell5399 : QuadraticCell :=
  ⟨96, ![21, 21, 28, 50, 51], ![129, 129, 171, 303, 309], 3272493/10^8, 270343261/10^8⟩
theorem cell5399_ok : cell5399.linearCheck = true ∨ cell5399.check = true :=
  Or.inl (by decide +kernel)

def cell5400 : QuadraticCell :=
  ⟨96, ![21, 21, 28, 51, 51], ![129, 129, 171, 309, 309], 3272493/10^8, 263877637/10^8⟩
theorem cell5400_ok : cell5400.linearCheck = true ∨ cell5400.check = true :=
  Or.inl (by decide +kernel)

def cell5401 : QuadraticCell :=
  ⟨96, ![21, 21, 29, 50, 50], ![129, 129, 177, 303, 303], 3272493/10^8, 277010031/10^8⟩
theorem cell5401_ok : cell5401.linearCheck = true ∨ cell5401.check = true :=
  Or.inl (by decide +kernel)

def cell5402 : QuadraticCell :=
  ⟨96, ![21, 21, 29, 50, 51], ![129, 129, 177, 303, 309], 3272493/10^8, 270566113/10^8⟩
theorem cell5402_ok : cell5402.linearCheck = true ∨ cell5402.check = true :=
  Or.inl (by decide +kernel)

def cell5403 : QuadraticCell :=
  ⟨96, ![21, 21, 29, 51, 51], ![129, 129, 177, 309, 309], 3272493/10^8, 264127107/10^8⟩
theorem cell5403_ok : cell5403.linearCheck = true ∨ cell5403.check = true :=
  Or.inl (by decide +kernel)

def cell5404 : QuadraticCell :=
  ⟨96, ![21, 21, 30, 48, 52], ![129, 129, 183, 291, 315], 3272493/10^8, 276550019/10^8⟩
theorem cell5404_ok : cell5404.linearCheck = true ∨ cell5404.check = true :=
  Or.inl (by decide +kernel)

def cell5405 : QuadraticCell :=
  ⟨96, ![21, 21, 30, 48, 53], ![129, 129, 183, 291, 321], 3272493/10^8, 270018099/10^8⟩
theorem cell5405_ok : cell5405.linearCheck = true ∨ cell5405.check = true :=
  Or.inl (by decide +kernel)

def cell5406 : QuadraticCell :=
  ⟨96, ![21, 21, 30, 49, 52], ![129, 129, 183, 297, 315], 3272493/10^8, 270349165/10^8⟩
theorem cell5406_ok : cell5406.linearCheck = true ∨ cell5406.check = true :=
  Or.inl (by decide +kernel)

def cell5407 : QuadraticCell :=
  ⟨96, ![21, 21, 30, 49, 53], ![129, 129, 183, 297, 321], 3272493/10^8, 263820500/10^8⟩
theorem cell5407_ok : cell5407.linearCheck = true ∨ cell5407.check = true :=
  Or.inl (by decide +kernel)

def cell5408 : QuadraticCell :=
  ⟨96, ![21, 21, 30, 50, 50], ![129, 129, 183, 303, 303], 3272493/10^8, 276933809/10^8⟩
theorem cell5408_ok : cell5408.linearCheck = true ∨ cell5408.check = true :=
  Or.inl (by decide +kernel)

def cell5409 : QuadraticCell :=
  ⟨96, ![21, 21, 30, 50, 51], ![129, 129, 183, 303, 309], 3272493/10^8, 270518958/10^8⟩
theorem cell5409_ok : cell5409.linearCheck = true ∨ cell5409.check = true :=
  Or.inl (by decide +kernel)

def cell5410 : QuadraticCell :=
  ⟨96, ![21, 21, 30, 50, 52], ![129, 129, 183, 303, 315], 3272493/10^8, 264036863/10^8⟩
theorem cell5410_ok : cell5410.linearCheck = true ∨ cell5410.check = true :=
  Or.inl (by decide +kernel)

def cell5411 : QuadraticCell :=
  ⟨96, ![21, 21, 30, 50, 53], ![129, 129, 183, 303, 321], 3272493/10^8, 257511258/10^8⟩
theorem cell5411_ok : cell5411.linearCheck = true ∨ cell5411.check = true :=
  Or.inr (by decide +kernel)

def cell5412 : QuadraticCell :=
  ⟨96, ![21, 21, 30, 51, 51], ![129, 129, 183, 309, 309], 3272493/10^8, 264110436/10^8⟩
theorem cell5412_ok : cell5412.linearCheck = true ∨ cell5412.check = true :=
  Or.inl (by decide +kernel)

def cell5413 : QuadraticCell :=
  ⟨96, ![21, 21, 30, 51, 52], ![129, 129, 183, 309, 315], 3272493/10^8, 257632957/10^8⟩
theorem cell5413_ok : cell5413.linearCheck = true ∨ cell5413.check = true :=
  Or.inr (by decide +kernel)

def cell5414 : QuadraticCell :=
  ⟨96, ![21, 21, 31, 48, 52], ![129, 129, 189, 291, 315], 3272493/10^8, 276160924/10^8⟩
theorem cell5414_ok : cell5414.linearCheck = true ∨ cell5414.check = true :=
  Or.inl (by decide +kernel)

def cell5415 : QuadraticCell :=
  ⟨96, ![21, 21, 31, 48, 53], ![129, 129, 189, 291, 321], 3272493/10^8, 269640307/10^8⟩
theorem cell5415_ok : cell5415.linearCheck = true ∨ cell5415.check = true :=
  Or.inl (by decide +kernel)

def cell5416 : QuadraticCell :=
  ⟨96, ![21, 21, 31, 49, 52], ![129, 129, 189, 297, 315], 3272493/10^8, 270011829/10^8⟩
theorem cell5416_ok : cell5416.linearCheck = true ∨ cell5416.check = true :=
  Or.inl (by decide +kernel)

def cell5417 : QuadraticCell :=
  ⟨96, ![21, 21, 31, 49, 53], ![129, 129, 189, 297, 321], 3272493/10^8, 263496019/10^8⟩
theorem cell5417_ok : cell5417.linearCheck = true ∨ cell5417.check = true :=
  Or.inl (by decide +kernel)

def cell5418 : QuadraticCell :=
  ⟨96, ![21, 21, 31, 50, 50], ![129, 129, 189, 303, 303], 3272493/10^8, 276583995/10^8⟩
theorem cell5418_ok : cell5418.linearCheck = true ∨ cell5418.check = true :=
  Or.inl (by decide +kernel)

def cell5419 : QuadraticCell :=
  ⟨96, ![21, 21, 31, 50, 51], ![129, 129, 189, 303, 309], 3272493/10^8, 270201859/10^8⟩
theorem cell5419_ok : cell5419.linearCheck = true ∨ cell5419.check = true :=
  Or.inl (by decide +kernel)

def cell5420 : QuadraticCell :=
  ⟨96, ![21, 21, 31, 50, 52], ![129, 129, 189, 303, 315], 3272493/10^8, 263743647/10^8⟩
theorem cell5420_ok : cell5420.linearCheck = true ∨ cell5420.check = true :=
  Or.inl (by decide +kernel)

def cell5421 : QuadraticCell :=
  ⟨96, ![21, 21, 31, 50, 53], ![129, 129, 189, 303, 321], 3272493/10^8, 257232333/10^8⟩
theorem cell5421_ok : cell5421.linearCheck = true ∨ cell5421.check = true :=
  Or.inr (by decide +kernel)

def cell5422 : QuadraticCell :=
  ⟨96, ![21, 21, 31, 51, 51], ![129, 129, 189, 309, 309], 3272493/10^8, 263827645/10^8⟩
theorem cell5422_ok : cell5422.linearCheck = true ∨ cell5422.check = true :=
  Or.inl (by decide +kernel)

def cell5423 : QuadraticCell :=
  ⟨96, ![21, 21, 31, 51, 52], ![129, 129, 189, 309, 315], 3272493/10^8, 257375509/10^8⟩
theorem cell5423_ok : cell5423.linearCheck = true ∨ cell5423.check = true :=
  Or.inr (by decide +kernel)

def cell5424 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 48, 52], ![129, 129, 195, 291, 315], 3272493/10^8, 275498989/10^8⟩
theorem cell5424_ok : cell5424.linearCheck = true ∨ cell5424.check = true :=
  Or.inl (by decide +kernel)

def cell5425 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 48, 53], ![129, 129, 195, 291, 321], 3272493/10^8, 268993384/10^8⟩
theorem cell5425_ok : cell5425.linearCheck = true ∨ cell5425.check = true :=
  Or.inl (by decide +kernel)

def cell5426 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 49, 52], ![129, 129, 195, 297, 315], 3272493/10^8, 269405093/10^8⟩
theorem cell5426_ok : cell5426.linearCheck = true ∨ cell5426.check = true :=
  Or.inl (by decide +kernel)

def cell5427 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 49, 53], ![129, 129, 195, 297, 321], 3272493/10^8, 262906022/10^8⟩
theorem cell5427_ok : cell5427.linearCheck = true ∨ cell5427.check = true :=
  Or.inl (by decide +kernel)

def cell5428 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 50, 50], ![129, 129, 195, 303, 303], 3272493/10^8, 275961050/10^8⟩
theorem cell5428_ok : cell5428.linearCheck = true ∨ cell5428.check = true :=
  Or.inl (by decide +kernel)

def cell5429 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 50, 51], ![129, 129, 195, 303, 309], 3272493/10^8, 269615224/10^8⟩
theorem cell5429_ok : cell5429.linearCheck = true ∨ cell5429.check = true :=
  Or.inl (by decide +kernel)

def cell5430 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 50, 52], ![129, 129, 195, 303, 315], 3272493/10^8, 263184729/10^8⟩
theorem cell5430_ok : cell5430.linearCheck = true ∨ cell5430.check = true :=
  Or.inl (by decide +kernel)

def cell5431 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 50, 53], ![129, 129, 195, 303, 321], 3272493/10^8, 256691783/10^8⟩
theorem cell5431_ok : cell5431.linearCheck = true ∨ cell5431.check = true :=
  Or.inr (by decide +kernel)

def cell5432 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 51, 51], ![129, 129, 195, 309, 309], 3272493/10^8, 263279091/10^8⟩
theorem cell5432_ok : cell5432.linearCheck = true ∨ cell5432.check = true :=
  Or.inl (by decide +kernel)

def cell5433 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 51, 52], ![129, 129, 195, 309, 315], 3272493/10^8, 256856326/10^8⟩
theorem cell5433_ok : cell5433.linearCheck = true ∨ cell5433.check = true :=
  Or.inr (by decide +kernel)

def cell5434 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 52, 55], ![129, 129, 195, 315, 333], 3272493/10^8, 230887346/10^8⟩
theorem cell5434_ok : cell5434.linearCheck = true ∨ cell5434.check = true :=
  Or.inr (by decide +kernel)

def cell5435 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 53, 54], ![129, 129, 195, 321, 327], 3272493/10^8, 230953152/10^8⟩
theorem cell5435_ok : cell5435.linearCheck = true ∨ cell5435.check = true :=
  Or.inr (by decide +kernel)

def cell5436 : QuadraticCell :=
  ⟨96, ![21, 21, 32, 53, 55], ![129, 129, 195, 321, 333], 3272493/10^8, 224409936/10^8⟩
theorem cell5436_ok : cell5436.linearCheck = true ∨ cell5436.check = true :=
  Or.inl (by decide +kernel)

def cell5437 : QuadraticCell :=
  ⟨96, ![21, 21, 33, 48, 52], ![129, 129, 201, 291, 315], 3272493/10^8, 274565089/10^8⟩
theorem cell5437_ok : cell5437.linearCheck = true ∨ cell5437.check = true :=
  Or.inl (by decide +kernel)

def cell5438 : QuadraticCell :=
  ⟨96, ![21, 21, 33, 48, 53], ![129, 129, 201, 291, 321], 3272493/10^8, 268078163/10^8⟩
theorem cell5438_ok : cell5438.linearCheck = true ∨ cell5438.check = true :=
  Or.inl (by decide +kernel)

def cell5439 : QuadraticCell :=
  ⟨96, ![21, 21, 33, 49, 52], ![129, 129, 201, 297, 315], 3272493/10^8, 268529739/10^8⟩
theorem cell5439_ok : cell5439.linearCheck = true ∨ cell5439.check = true :=
  Or.inl (by decide +kernel)

def cell5440 : QuadraticCell :=
  ⟨96, ![21, 21, 33, 49, 53], ![129, 129, 201, 297, 321], 3272493/10^8, 262051253/10^8⟩
theorem cell5440_ok : cell5440.linearCheck = true ∨ cell5440.check = true :=
  Or.inl (by decide +kernel)

def cell5441 : QuadraticCell :=
  ⟨96, ![21, 21, 33, 50, 50], ![129, 129, 201, 303, 303], 3272493/10^8, 275065799/10^8⟩
theorem cell5441_ok : cell5441.linearCheck = true ∨ cell5441.check = true :=
  Or.inl (by decide +kernel)

def cell5442 : QuadraticCell :=
  ⟨96, ![21, 21, 33, 50, 51], ![129, 129, 201, 303, 309], 3272493/10^8, 268759810/10^8⟩
theorem cell5442_ok : cell5442.linearCheck = true ∨ cell5442.check = true :=
  Or.inl (by decide +kernel)

def cell5443 : QuadraticCell :=
  ⟨96, ![21, 21, 33, 50, 52], ![129, 129, 201, 303, 315], 3272493/10^8, 262360815/10^8⟩
theorem cell5443_ok : cell5443.linearCheck = true ∨ cell5443.check = true :=
  Or.inl (by decide +kernel)

def cell5444 : QuadraticCell :=
  ⟨96, ![21, 21, 33, 51, 51], ![129, 129, 201, 309, 309], 3272493/10^8, 262465465/10^8⟩
theorem cell5444_ok : cell5444.linearCheck = true ∨ cell5444.check = true :=
  Or.inl (by decide +kernel)

def cell5445 : QuadraticCell :=
  ⟨96, ![21, 21, 33, 52, 55], ![129, 129, 201, 315, 333], 3272493/10^8, 230187572/10^8⟩
theorem cell5445_ok : cell5445.linearCheck = true ∨ cell5445.check = true :=
  Or.inr (by decide +kernel)

def cell5446 : QuadraticCell :=
  ⟨96, ![21, 21, 33, 53, 54], ![129, 129, 201, 321, 327], 3272493/10^8, 230277436/10^8⟩
theorem cell5446_ok : cell5446.linearCheck = true ∨ cell5446.check = true :=
  Or.inr (by decide +kernel)

def cell5447 : QuadraticCell :=
  ⟨96, ![21, 21, 33, 53, 55], ![129, 129, 201, 321, 333], 3272493/10^8, 223739440/10^8⟩
theorem cell5447_ok : cell5447.linearCheck = true ∨ cell5447.check = true :=
  Or.inl (by decide +kernel)

def cell5448 : QuadraticCell :=
  ⟨96, ![21, 21, 34, 50, 50], ![129, 129, 207, 303, 303], 3272493/10^8, 273899426/10^8⟩
theorem cell5448_ok : cell5448.linearCheck = true ∨ cell5448.check = true :=
  Or.inl (by decide +kernel)

def cell5449 : QuadraticCell :=
  ⟨96, ![21, 21, 34, 50, 51], ![129, 129, 207, 303, 309], 3272493/10^8, 267636724/10^8⟩
theorem cell5449_ok : cell5449.linearCheck = true ∨ cell5449.check = true :=
  Or.inl (by decide +kernel)

def cell5450 : QuadraticCell :=
  ⟨96, ![21, 21, 34, 50, 52], ![129, 129, 207, 303, 315], 3272493/10^8, 261272946/10^8⟩
theorem cell5450_ok : cell5450.linearCheck = true ∨ cell5450.check = true :=
  Or.inr (by decide +kernel)

def cell5451 : QuadraticCell :=
  ⟨96, ![21, 21, 34, 51, 51], ![129, 129, 207, 309, 309], 3272493/10^8, 261387796/10^8⟩
theorem cell5451_ok : cell5451.linearCheck = true ∨ cell5451.check = true :=
  Or.inl (by decide +kernel)

def cell5452 : QuadraticCell :=
  ⟨96, ![21, 21, 34, 52, 55], ![129, 129, 207, 315, 333], 3272493/10^8, 229246002/10^8⟩
theorem cell5452_ok : cell5452.linearCheck = true ∨ cell5452.check = true :=
  Or.inr (by decide +kernel)

def cell5453 : QuadraticCell :=
  ⟨96, ![21, 21, 34, 53, 54], ![129, 129, 207, 321, 327], 3272493/10^8, 229359827/10^8⟩
theorem cell5453_ok : cell5453.linearCheck = true ∨ cell5453.check = true :=
  Or.inr (by decide +kernel)

def cell5454 : QuadraticCell :=
  ⟨96, ![21, 21, 34, 53, 55], ![129, 129, 207, 321, 333], 3272493/10^8, 222832398/10^8⟩
theorem cell5454_ok : cell5454.linearCheck = true ∨ cell5454.check = true :=
  Or.inl (by decide +kernel)

def cell5455 : QuadraticCell :=
  ⟨96, ![21, 21, 35, 50, 50], ![129, 129, 213, 303, 303], 3272493/10^8, 272463482/10^8⟩
theorem cell5455_ok : cell5455.linearCheck = true ∨ cell5455.check = true :=
  Or.inl (by decide +kernel)

def cell5456 : QuadraticCell :=
  ⟨96, ![21, 21, 35, 50, 51], ![129, 129, 213, 303, 309], 3272493/10^8, 266247425/10^8⟩
theorem cell5456_ok : cell5456.linearCheck = true ∨ cell5456.check = true :=
  Or.inl (by decide +kernel)

def cell5457 : QuadraticCell :=
  ⟨96, ![21, 21, 35, 50, 52], ![129, 129, 213, 303, 315], 3272493/10^8, 259922501/10^8⟩
theorem cell5457_ok : cell5457.linearCheck = true ∨ cell5457.check = true :=
  Or.inr (by decide +kernel)

def cell5458 : QuadraticCell :=
  ⟨96, ![21, 21, 35, 51, 51], ![129, 129, 213, 309, 309], 3272493/10^8, 260047451/10^8⟩
theorem cell5458_ok : cell5458.linearCheck = true ∨ cell5458.check = true :=
  Or.inr (by decide +kernel)

def cell5459 : QuadraticCell :=
  ⟨96, ![21, 21, 35, 52, 55], ![129, 129, 213, 315, 333], 3272493/10^8, 228063705/10^8⟩
theorem cell5459_ok : cell5459.linearCheck = true ∨ cell5459.check = true :=
  Or.inl (by decide +kernel)

def cell5460 : QuadraticCell :=
  ⟨96, ![21, 21, 35, 53, 54], ![129, 129, 213, 321, 327], 3272493/10^8, 228201363/10^8⟩
theorem cell5460_ok : cell5460.linearCheck = true ∨ cell5460.check = true :=
  Or.inl (by decide +kernel)

def cell5461 : QuadraticCell :=
  ⟨96, ![21, 21, 35, 53, 55], ![129, 129, 213, 321, 333], 3272493/10^8, 221689819/10^8⟩
theorem cell5461_ok : cell5461.linearCheck = true ∨ cell5461.check = true :=
  Or.inl (by decide +kernel)

def cell5462 : QuadraticCell :=
  ⟨96, ![21, 21, 37, 53, 53], ![129, 129, 225, 321, 321], 3272493/10^8, 231558573/10^8⟩
theorem cell5462_ok : cell5462.linearCheck = true ∨ cell5462.check = true :=
  Or.inr (by decide +kernel)

def cell5463 : QuadraticCell :=
  ⟨96, ![21, 22, 32, 53, 55], ![129, 135, 195, 321, 333], 3272493/10^8, 228183593/10^8⟩
theorem cell5463_ok : cell5463.linearCheck = true ∨ cell5463.check = true :=
  Or.inl (by decide +kernel)

def cell5464 : QuadraticCell :=
  ⟨96, ![21, 22, 33, 53, 55], ![129, 135, 201, 321, 333], 3272493/10^8, 227665675/10^8⟩
theorem cell5464_ok : cell5464.linearCheck = true ∨ cell5464.check = true :=
  Or.inl (by decide +kernel)

def cell5465 : QuadraticCell :=
  ⟨96, ![21, 22, 34, 52, 55], ![129, 135, 207, 315, 333], 3272493/10^8, 233290570/10^8⟩
theorem cell5465_ok : cell5465.linearCheck = true ∨ cell5465.check = true :=
  Or.inr (by decide +kernel)

def cell5466 : QuadraticCell :=
  ⟨96, ![21, 22, 34, 53, 55], ![129, 135, 207, 321, 333], 3272493/10^8, 226907820/10^8⟩
theorem cell5466_ok : cell5466.linearCheck = true ∨ cell5466.check = true :=
  Or.inl (by decide +kernel)

def cell5467 : QuadraticCell :=
  ⟨96, ![21, 22, 35, 52, 55], ![129, 135, 213, 315, 333], 3272493/10^8, 232250473/10^8⟩
theorem cell5467_ok : cell5467.linearCheck = true ∨ cell5467.check = true :=
  Or.inr (by decide +kernel)

def cell5468 : QuadraticCell :=
  ⟨96, ![21, 22, 35, 53, 54], ![129, 135, 213, 321, 327], 3272493/10^8, 232406524/10^8⟩
theorem cell5468_ok : cell5468.linearCheck = true ∨ cell5468.check = true :=
  Or.inr (by decide +kernel)

def cell5469 : QuadraticCell :=
  ⟨96, ![21, 22, 35, 53, 55], ![129, 135, 213, 321, 333], 3272493/10^8, 225910880/10^8⟩
theorem cell5469_ok : cell5469.linearCheck = true ∨ cell5469.check = true :=
  Or.inl (by decide +kernel)

def cell5470 : QuadraticCell :=
  ⟨96, ![21, 23, 32, 52, 52], ![129, 141, 195, 315, 315], 3272493/10^8, 257627720/10^8⟩
theorem cell5470_ok : cell5470.linearCheck = true ∨ cell5470.check = true :=
  Or.inr (by decide +kernel)

def cell5471 : QuadraticCell :=
  ⟨96, ![21, 23, 32, 53, 55], ![129, 141, 195, 321, 333], 3272493/10^8, 231731191/10^8⟩
theorem cell5471_ok : cell5471.linearCheck = true ∨ cell5471.check = true :=
  Or.inr (by decide +kernel)

def cell5472 : QuadraticCell :=
  ⟨96, ![21, 23, 33, 52, 52], ![129, 141, 201, 315, 315], 3272493/10^8, 257160798/10^8⟩
theorem cell5472_ok : cell5472.linearCheck = true ∨ cell5472.check = true :=
  Or.inr (by decide +kernel)

def cell5473 : QuadraticCell :=
  ⟨96, ![21, 23, 33, 53, 55], ![129, 141, 201, 321, 333], 3272493/10^8, 231368100/10^8⟩
theorem cell5473_ok : cell5473.linearCheck = true ∨ cell5473.check = true :=
  Or.inr (by decide +kernel)

def cell5474 : QuadraticCell :=
  ⟨96, ![21, 23, 34, 53, 55], ![129, 141, 207, 321, 333], 3272493/10^8, 230761970/10^8⟩
theorem cell5474_ok : cell5474.linearCheck = true ∨ cell5474.check = true :=
  Or.inr (by decide +kernel)

def cell5475 : QuadraticCell :=
  ⟨96, ![21, 23, 35, 53, 55], ![129, 141, 213, 321, 333], 3272493/10^8, 229913489/10^8⟩
theorem cell5475_ok : cell5475.linearCheck = true ∨ cell5475.check = true :=
  Or.inr (by decide +kernel)

def cell5476 : QuadraticCell :=
  ⟨96, ![22, 22, 32, 54, 54], ![135, 135, 195, 327, 327], 3272493/10^8, 232120566/10^8⟩
theorem cell5476_ok : cell5476.linearCheck = true ∨ cell5476.check = true :=
  Or.inr (by decide +kernel)

def cell5477 : QuadraticCell :=
  ⟨96, ![22, 22, 32, 54, 55], ![135, 135, 195, 327, 333], 3272493/10^8, 225589707/10^8⟩
theorem cell5477_ok : cell5477.linearCheck = true ∨ cell5477.check = true :=
  Or.inl (by decide +kernel)

def cell5478 : QuadraticCell :=
  ⟨96, ![22, 22, 32, 55, 55], ![135, 135, 195, 333, 333], 3272493/10^8, 219059622/10^8⟩
theorem cell5478_ok : cell5478.linearCheck = true ∨ cell5478.check = true :=
  Or.inl (by decide +kernel)

def cell5479 : QuadraticCell :=
  ⟨96, ![22, 22, 33, 54, 54], ![135, 135, 201, 327, 327], 3272493/10^8, 231762344/10^8⟩
theorem cell5479_ok : cell5479.linearCheck = true ∨ cell5479.check = true :=
  Or.inr (by decide +kernel)

def cell5480 : QuadraticCell :=
  ⟨96, ![22, 22, 33, 54, 55], ![135, 135, 201, 327, 333], 3272493/10^8, 225245914/10^8⟩
theorem cell5480_ok : cell5480.linearCheck = true ∨ cell5480.check = true :=
  Or.inl (by decide +kernel)

def cell5481 : QuadraticCell :=
  ⟨96, ![22, 22, 33, 55, 55], ![135, 135, 201, 333, 333], 3272493/10^8, 218731119/10^8⟩
theorem cell5481_ok : cell5481.linearCheck = true ∨ cell5481.check = true :=
  Or.inl (by decide +kernel)

def cell5482 : QuadraticCell :=
  ⟨96, ![22, 22, 34, 54, 54], ![135, 135, 207, 327, 327], 3272493/10^8, 231160767/10^8⟩
theorem cell5482_ok : cell5482.linearCheck = true ∨ cell5482.check = true :=
  Or.inr (by decide +kernel)

def cell5483 : QuadraticCell :=
  ⟨96, ![22, 22, 34, 54, 55], ![135, 135, 207, 327, 333], 3272493/10^8, 224664073/10^8⟩
theorem cell5483_ok : cell5483.linearCheck = true ∨ cell5483.check = true :=
  Or.inl (by decide +kernel)

def cell5484 : QuadraticCell :=
  ⟨96, ![22, 22, 34, 55, 55], ![135, 135, 207, 333, 333], 3272493/10^8, 218170197/10^8⟩
theorem cell5484_ok : cell5484.linearCheck = true ∨ cell5484.check = true :=
  Or.inl (by decide +kernel)

def cell5485 : QuadraticCell :=
  ⟨96, ![22, 22, 35, 54, 54], ![135, 135, 213, 327, 327], 3272493/10^8, 230316517/10^8⟩
theorem cell5485_ok : cell5485.linearCheck = true ∨ cell5485.check = true :=
  Or.inr (by decide +kernel)

def cell5486 : QuadraticCell :=
  ⟨96, ![22, 22, 35, 54, 55], ![135, 135, 213, 327, 333], 3272493/10^8, 223844834/10^8⟩
theorem cell5486_ok : cell5486.linearCheck = true ∨ cell5486.check = true :=
  Or.inl (by decide +kernel)

def cell5487 : QuadraticCell :=
  ⟨96, ![22, 22, 35, 55, 55], ![135, 135, 213, 333, 333], 3272493/10^8, 217377470/10^8⟩
theorem cell5487_ok : cell5487.linearCheck = true ∨ cell5487.check = true :=
  Or.inl (by decide +kernel)

def cell5488 : QuadraticCell :=
  ⟨96, ![22, 22, 36, 54, 54], ![135, 135, 219, 327, 327], 3272493/10^8, 229230551/10^8⟩
theorem cell5488_ok : cell5488.linearCheck = true ∨ cell5488.check = true :=
  Or.inr (by decide +kernel)

def cell5489 : QuadraticCell :=
  ⟨96, ![22, 22, 36, 54, 55], ![135, 135, 219, 327, 333], 3272493/10^8, 222789108/10^8⟩
theorem cell5489_ok : cell5489.linearCheck = true ∨ cell5489.check = true :=
  Or.inl (by decide +kernel)

def cell5490 : QuadraticCell :=
  ⟨96, ![22, 22, 36, 55, 55], ![135, 135, 219, 333, 333], 3272493/10^8, 216353809/10^8⟩
theorem cell5490_ok : cell5490.linearCheck = true ∨ cell5490.check = true :=
  Or.inl (by decide +kernel)

def cell5491 : QuadraticCell :=
  ⟨96, ![22, 22, 37, 54, 54], ![135, 135, 225, 327, 327], 3272493/10^8, 227904104/10^8⟩
theorem cell5491_ok : cell5491.linearCheck = true ∨ cell5491.check = true :=
  Or.inl (by decide +kernel)

def cell5492 : QuadraticCell :=
  ⟨96, ![22, 22, 37, 54, 55], ![135, 135, 225, 327, 333], 3272493/10^8, 221498071/10^8⟩
theorem cell5492_ok : cell5492.linearCheck = true ∨ cell5492.check = true :=
  Or.inl (by decide +kernel)

def cell5493 : QuadraticCell :=
  ⟨96, ![22, 22, 37, 55, 55], ![135, 135, 225, 333, 333], 3272493/10^8, 215100334/10^8⟩
theorem cell5493_ok : cell5493.linearCheck = true ∨ cell5493.check = true :=
  Or.inl (by decide +kernel)

def cell5494 : QuadraticCell :=
  ⟨96, ![22, 22, 38, 54, 54], ![135, 135, 231, 327, 327], 3272493/10^8, 226338682/10^8⟩
theorem cell5494_ok : cell5494.linearCheck = true ∨ cell5494.check = true :=
  Or.inl (by decide +kernel)

def cell5495 : QuadraticCell :=
  ⟨96, ![22, 22, 38, 54, 55], ![135, 135, 231, 327, 333], 3272493/10^8, 219973165/10^8⟩
theorem cell5495_ok : cell5495.linearCheck = true ∨ cell5495.check = true :=
  Or.inl (by decide +kernel)

def cell5496 : QuadraticCell :=
  ⟨96, ![22, 22, 38, 55, 55], ![135, 135, 231, 333, 333], 3272493/10^8, 213618422/10^8⟩
theorem cell5496_ok : cell5496.linearCheck = true ∨ cell5496.check = true :=
  Or.inl (by decide +kernel)

def cell5497 : QuadraticCell :=
  ⟨96, ![22, 22, 39, 54, 54], ![135, 135, 237, 327, 327], 3272493/10^8, 224536068/10^8⟩
theorem cell5497_ok : cell5497.linearCheck = true ∨ cell5497.check = true :=
  Or.inl (by decide +kernel)

def cell5498 : QuadraticCell :=
  ⟨96, ![22, 22, 39, 54, 55], ![135, 135, 237, 327, 333], 3272493/10^8, 218216089/10^8⟩
theorem cell5498_ok : cell5498.linearCheck = true ∨ cell5498.check = true :=
  Or.inl (by decide +kernel)

def cell5499 : QuadraticCell :=
  ⟨96, ![22, 22, 39, 55, 55], ![135, 135, 237, 333, 333], 3272493/10^8, 211909698/10^8⟩
theorem cell5499_ok : cell5499.linearCheck = true ∨ cell5499.check = true :=
  Or.inl (by decide +kernel)

def cell5500 : QuadraticCell :=
  ⟨96, ![22, 23, 32, 54, 55], ![135, 141, 195, 327, 333], 3272493/10^8, 229281246/10^8⟩
theorem cell5500_ok : cell5500.linearCheck = true ∨ cell5500.check = true :=
  Or.inr (by decide +kernel)

def cell5501 : QuadraticCell :=
  ⟨96, ![22, 23, 32, 55, 55], ![135, 141, 195, 333, 333], 3272493/10^8, 222763261/10^8⟩
theorem cell5501_ok : cell5501.linearCheck = true ∨ cell5501.check = true :=
  Or.inl (by decide +kernel)

def cell5502 : QuadraticCell :=
  ⟨96, ![22, 23, 33, 54, 55], ![135, 141, 201, 327, 333], 3272493/10^8, 229091337/10^8⟩
theorem cell5502_ok : cell5502.linearCheck = true ∨ cell5502.check = true :=
  Or.inr (by decide +kernel)

def cell5503 : QuadraticCell :=
  ⟨96, ![22, 23, 33, 55, 55], ![135, 141, 201, 333, 333], 3272493/10^8, 222592901/10^8⟩
theorem cell5503_ok : cell5503.linearCheck = true ∨ cell5503.check = true :=
  Or.inl (by decide +kernel)

def cell5504 : QuadraticCell :=
  ⟨96, ![22, 23, 34, 54, 55], ![135, 141, 207, 327, 333], 3272493/10^8, 228660129/10^8⟩
theorem cell5504_ok : cell5504.linearCheck = true ∨ cell5504.check = true :=
  Or.inr (by decide +kernel)

def cell5505 : QuadraticCell :=
  ⟨96, ![22, 23, 34, 55, 55], ![135, 141, 207, 333, 333], 3272493/10^8, 222186682/10^8⟩
theorem cell5505_ok : cell5505.linearCheck = true ∨ cell5505.check = true :=
  Or.inl (by decide +kernel)

def cell5506 : QuadraticCell :=
  ⟨96, ![22, 23, 35, 54, 55], ![135, 141, 213, 327, 333], 3272493/10^8, 227988108/10^8⟩
theorem cell5506_ok : cell5506.linearCheck = true ∨ cell5506.check = true :=
  Or.inl (by decide +kernel)

def cell5507 : QuadraticCell :=
  ⟨96, ![22, 23, 35, 55, 55], ![135, 141, 213, 333, 333], 3272493/10^8, 221545053/10^8⟩
theorem cell5507_ok : cell5507.linearCheck = true ∨ cell5507.check = true :=
  Or.inl (by decide +kernel)

def cell5508 : QuadraticCell :=
  ⟨96, ![22, 23, 36, 54, 55], ![135, 141, 219, 327, 333], 3272493/10^8, 227076028/10^8⟩
theorem cell5508_ok : cell5508.linearCheck = true ∨ cell5508.check = true :=
  Or.inl (by decide +kernel)

def cell5509 : QuadraticCell :=
  ⟨96, ![22, 23, 36, 55, 55], ![135, 141, 219, 333, 333], 3272493/10^8, 220668722/10^8⟩
theorem cell5509_ok : cell5509.linearCheck = true ∨ cell5509.check = true :=
  Or.inl (by decide +kernel)

def cell5510 : QuadraticCell :=
  ⟨96, ![22, 23, 37, 54, 54], ![135, 141, 225, 327, 327], 3272493/10^8, 232301042/10^8⟩
theorem cell5510_ok : cell5510.linearCheck = true ∨ cell5510.check = true :=
  Or.inr (by decide +kernel)

def cell5511 : QuadraticCell :=
  ⟨96, ![22, 23, 37, 54, 55], ![135, 141, 225, 327, 333], 3272493/10^8, 225924916/10^8⟩
theorem cell5511_ok : cell5511.linearCheck = true ∨ cell5511.check = true :=
  Or.inl (by decide +kernel)

def cell5512 : QuadraticCell :=
  ⟨96, ![22, 23, 37, 55, 55], ![135, 141, 225, 333, 333], 3272493/10^8, 219558658/10^8⟩
theorem cell5512_ok : cell5512.linearCheck = true ∨ cell5512.check = true :=
  Or.inl (by decide +kernel)

def cell5513 : QuadraticCell :=
  ⟨96, ![22, 23, 38, 54, 54], ![135, 141, 231, 327, 327], 3272493/10^8, 230868520/10^8⟩
theorem cell5513_ok : cell5513.linearCheck = true ∨ cell5513.check = true :=
  Or.inr (by decide +kernel)

def cell5514 : QuadraticCell :=
  ⟨96, ![22, 23, 38, 54, 55], ![135, 141, 231, 327, 333], 3272493/10^8, 224536068/10^8⟩
theorem cell5514_ok : cell5514.linearCheck = true ∨ cell5514.check = true :=
  Or.inl (by decide +kernel)

def cell5515 : QuadraticCell :=
  ⟨96, ![22, 23, 38, 55, 55], ![135, 141, 231, 333, 333], 3272493/10^8, 218216089/10^8⟩
theorem cell5515_ok : cell5515.linearCheck = true ∨ cell5515.check = true :=
  Or.inl (by decide +kernel)

def cell5516 : QuadraticCell :=
  ⟨96, ![22, 23, 39, 54, 54], ![135, 141, 237, 327, 327], 3272493/10^8, 229194987/10^8⟩
theorem cell5516_ok : cell5516.linearCheck = true ∨ cell5516.check = true :=
  Or.inr (by decide +kernel)

def cell5517 : QuadraticCell :=
  ⟨96, ![22, 23, 39, 54, 55], ![135, 141, 237, 327, 333], 3272493/10^8, 222911050/10^8⟩
theorem cell5517_ok : cell5517.linearCheck = true ∨ cell5517.check = true :=
  Or.inl (by decide +kernel)

def cell5518 : QuadraticCell :=
  ⟨96, ![22, 23, 39, 55, 55], ![135, 141, 237, 333, 333], 3272493/10^8, 216642501/10^8⟩
theorem cell5518_ok : cell5518.linearCheck = true ∨ cell5518.check = true :=
  Or.inl (by decide +kernel)

def cell5519 : QuadraticCell :=
  ⟨96, ![22, 24, 34, 54, 56], ![135, 147, 207, 327, 339], 3272493/10^8, 225924279/10^8⟩
theorem cell5519_ok : cell5519.linearCheck = true ∨ cell5519.check = true :=
  Or.inl (by decide +kernel)

def cell5520 : QuadraticCell :=
  ⟨96, ![22, 24, 34, 54, 57], ![135, 147, 207, 327, 345], 3272493/10^8, 219385834/10^8⟩
theorem cell5520_ok : cell5520.linearCheck = true ∨ cell5520.check = true :=
  Or.inl (by decide +kernel)

def cell5521 : QuadraticCell :=
  ⟨96, ![22, 24, 34, 55, 56], ![135, 147, 207, 333, 339], 3272493/10^8, 219478536/10^8⟩
theorem cell5521_ok : cell5521.linearCheck = true ∨ cell5521.check = true :=
  Or.inl (by decide +kernel)

def cell5522 : QuadraticCell :=
  ⟨96, ![22, 24, 34, 55, 57], ![135, 147, 207, 333, 345], 3272493/10^8, 212941548/10^8⟩
theorem cell5522_ok : cell5522.linearCheck = true ∨ cell5522.check = true :=
  Or.inl (by decide +kernel)

def cell5523 : QuadraticCell :=
  ⟨96, ![22, 24, 35, 54, 56], ![135, 147, 213, 327, 339], 3272493/10^8, 225424046/10^8⟩
theorem cell5523_ok : cell5523.linearCheck = true ∨ cell5523.check = true :=
  Or.inl (by decide +kernel)

def cell5524 : QuadraticCell :=
  ⟨96, ![22, 24, 35, 54, 57], ![135, 147, 213, 327, 345], 3272493/10^8, 218896194/10^8⟩
theorem cell5524_ok : cell5524.linearCheck = true ∨ cell5524.check = true :=
  Or.inl (by decide +kernel)

def cell5525 : QuadraticCell :=
  ⟨96, ![22, 24, 35, 55, 56], ![135, 147, 213, 333, 339], 3272493/10^8, 219014188/10^8⟩
theorem cell5525_ok : cell5525.linearCheck = true ∨ cell5525.check = true :=
  Or.inl (by decide +kernel)

def cell5526 : QuadraticCell :=
  ⟨96, ![22, 24, 35, 55, 57], ![135, 147, 213, 333, 345], 3272493/10^8, 212489219/10^8⟩
theorem cell5526_ok : cell5526.linearCheck = true ∨ cell5526.check = true :=
  Or.inl (by decide +kernel)

def cell5527 : QuadraticCell :=
  ⟨96, ![22, 24, 36, 54, 56], ![135, 147, 219, 327, 339], 3272493/10^8, 224685715/10^8⟩
theorem cell5527_ok : cell5527.linearCheck = true ∨ cell5527.check = true :=
  Or.inl (by decide +kernel)

def cell5528 : QuadraticCell :=
  ⟨96, ![22, 24, 36, 54, 57], ![135, 147, 219, 327, 345], 3272493/10^8, 218174063/10^8⟩
theorem cell5528_ok : cell5528.linearCheck = true ∨ cell5528.check = true :=
  Or.inl (by decide +kernel)

def cell5529 : QuadraticCell :=
  ⟨96, ![22, 24, 36, 55, 56], ![135, 147, 219, 333, 339], 3272493/10^8, 218317232/10^8⟩
theorem cell5529_ok : cell5529.linearCheck = true ∨ cell5529.check = true :=
  Or.inl (by decide +kernel)

def cell5530 : QuadraticCell :=
  ⟨96, ![22, 24, 36, 55, 57], ![135, 147, 219, 333, 345], 3272493/10^8, 211810235/10^8⟩
theorem cell5530_ok : cell5530.linearCheck = true ∨ cell5530.check = true :=
  Or.inl (by decide +kernel)

def cell5531 : QuadraticCell :=
  ⟨96, ![22, 24, 37, 54, 56], ![135, 147, 225, 327, 339], 3272493/10^8, 223710110/10^8⟩
theorem cell5531_ok : cell5531.linearCheck = true ∨ cell5531.check = true :=
  Or.inl (by decide +kernel)

def cell5532 : QuadraticCell :=
  ⟨96, ![22, 24, 37, 54, 57], ![135, 147, 225, 327, 345], 3272493/10^8, 217220235/10^8⟩
theorem cell5532_ok : cell5532.linearCheck = true ∨ cell5532.check = true :=
  Or.inl (by decide +kernel)

def cell5533 : QuadraticCell :=
  ⟨96, ![22, 24, 37, 55, 56], ![135, 147, 225, 333, 339], 3272493/10^8, 217388432/10^8⟩
theorem cell5533_ok : cell5533.linearCheck = true ∨ cell5533.check = true :=
  Or.inl (by decide +kernel)

def cell5534 : QuadraticCell :=
  ⟨96, ![22, 24, 37, 55, 57], ![135, 147, 225, 333, 345], 3272493/10^8, 210905330/10^8⟩
theorem cell5534_ok : cell5534.linearCheck = true ∨ cell5534.check = true :=
  Or.inl (by decide +kernel)

def cell5535 : QuadraticCell :=
  ⟨96, ![22, 24, 38, 54, 56], ![135, 147, 231, 327, 339], 3272493/10^8, 222498319/10^8⟩
theorem cell5535_ok : cell5535.linearCheck = true ∨ cell5535.check = true :=
  Or.inl (by decide +kernel)

def cell5536 : QuadraticCell :=
  ⟨96, ![22, 24, 38, 54, 57], ![135, 147, 231, 327, 345], 3272493/10^8, 216035757/10^8⟩
theorem cell5536_ok : cell5536.linearCheck = true ∨ cell5536.check = true :=
  Or.inl (by decide +kernel)

def cell5537 : QuadraticCell :=
  ⟨96, ![22, 24, 38, 55, 56], ![135, 147, 231, 333, 339], 3272493/10^8, 216228810/10^8⟩
theorem cell5537_ok : cell5537.linearCheck = true ∨ cell5537.check = true :=
  Or.inl (by decide +kernel)

def cell5538 : QuadraticCell :=
  ⟨96, ![22, 24, 38, 55, 57], ![135, 147, 231, 333, 345], 3272493/10^8, 209775487/10^8⟩
theorem cell5538_ok : cell5538.linearCheck = true ∨ cell5538.check = true :=
  Or.inl (by decide +kernel)

def cell5539 : QuadraticCell :=
  ⟨96, ![22, 24, 39, 54, 56], ![135, 147, 237, 327, 339], 3272493/10^8, 221051694/10^8⟩
theorem cell5539_ok : cell5539.linearCheck = true ∨ cell5539.check = true :=
  Or.inl (by decide +kernel)

def cell5540 : QuadraticCell :=
  ⟨96, ![22, 24, 39, 54, 57], ![135, 147, 237, 327, 345], 3272493/10^8, 214621928/10^8⟩
theorem cell5540_ok : cell5540.linearCheck = true ∨ cell5540.check = true :=
  Or.inl (by decide +kernel)

def cell5541 : QuadraticCell :=
  ⟨96, ![22, 24, 39, 55, 56], ![135, 147, 237, 333, 339], 3272493/10^8, 214839637/10^8⟩
theorem cell5541_ok : cell5541.linearCheck = true ∨ cell5541.check = true :=
  Or.inl (by decide +kernel)

def cell5542 : QuadraticCell :=
  ⟨96, ![22, 24, 39, 55, 57], ![135, 147, 237, 333, 345], 3272493/10^8, 208421929/10^8⟩
theorem cell5542_ok : cell5542.linearCheck = true ∨ cell5542.check = true :=
  Or.inl (by decide +kernel)

def cell5543 : QuadraticCell :=
  ⟨96, ![22, 25, 34, 54, 56], ![135, 153, 207, 327, 339], 3272493/10^8, 229486509/10^8⟩
theorem cell5543_ok : cell5543.linearCheck = true ∨ cell5543.check = true :=
  Or.inr (by decide +kernel)

def cell5544 : QuadraticCell :=
  ⟨96, ![22, 25, 34, 54, 57], ![135, 153, 207, 327, 345], 3272493/10^8, 222956500/10^8⟩
theorem cell5544_ok : cell5544.linearCheck = true ∨ cell5544.check = true :=
  Or.inl (by decide +kernel)

def cell5545 : QuadraticCell :=
  ⟨96, ![22, 25, 34, 55, 56], ![135, 153, 207, 333, 339], 3272493/10^8, 223070240/10^8⟩
theorem cell5545_ok : cell5545.linearCheck = true ∨ cell5545.check = true :=
  Or.inl (by decide +kernel)

def cell5546 : QuadraticCell :=
  ⟨96, ![22, 25, 34, 55, 57], ![135, 153, 207, 333, 345], 3272493/10^8, 216542802/10^8⟩
theorem cell5546_ok : cell5546.linearCheck = true ∨ cell5546.check = true :=
  Or.inl (by decide +kernel)

def cell5547 : QuadraticCell :=
  ⟨96, ![22, 25, 35, 54, 56], ![135, 153, 213, 327, 339], 3272493/10^8, 229142366/10^8⟩
theorem cell5547_ok : cell5547.linearCheck = true ∨ cell5547.check = true :=
  Or.inr (by decide +kernel)

def cell5548 : QuadraticCell :=
  ⟨96, ![22, 25, 35, 54, 57], ![135, 153, 213, 327, 345], 3272493/10^8, 222627369/10^8⟩
theorem cell5548_ok : cell5548.linearCheck = true ∨ cell5548.check = true :=
  Or.inl (by decide +kernel)

def cell5549 : QuadraticCell :=
  ⟨96, ![22, 25, 35, 55, 56], ![135, 153, 213, 333, 339], 3272493/10^8, 222765940/10^8⟩
theorem cell5549_ok : cell5549.linearCheck = true ∨ cell5549.check = true :=
  Or.inl (by decide +kernel)

def cell5550 : QuadraticCell :=
  ⟨96, ![22, 25, 35, 55, 57], ![135, 153, 213, 333, 345], 3272493/10^8, 216255164/10^8⟩
theorem cell5550_ok : cell5550.linearCheck = true ∨ cell5550.check = true :=
  Or.inl (by decide +kernel)

def cell5551 : QuadraticCell :=
  ⟨96, ![22, 25, 36, 54, 56], ![135, 153, 219, 327, 339], 3272493/10^8, 228556960/10^8⟩
theorem cell5551_ok : cell5551.linearCheck = true ∨ cell5551.check = true :=
  Or.inl (by decide +kernel)

def cell5552 : QuadraticCell :=
  ⟨96, ![22, 25, 36, 54, 57], ![135, 153, 219, 327, 345], 3272493/10^8, 222062409/10^8⟩
theorem cell5552_ok : cell5552.linearCheck = true ∨ cell5552.check = true :=
  Or.inl (by decide +kernel)

def cell5553 : QuadraticCell :=
  ⟨96, ![22, 25, 36, 55, 56], ![135, 153, 219, 333, 339], 3272493/10^8, 222225680/10^8⟩
theorem cell5553_ok : cell5553.linearCheck = true ∨ cell5553.check = true :=
  Or.inl (by decide +kernel)

def cell5554 : QuadraticCell :=
  ⟨96, ![22, 25, 36, 55, 57], ![135, 153, 219, 333, 345], 3272493/10^8, 215737324/10^8⟩
theorem cell5554_ok : cell5554.linearCheck = true ∨ cell5554.check = true :=
  Or.inl (by decide +kernel)

def cell5555 : QuadraticCell :=
  ⟨96, ![22, 25, 37, 54, 56], ![135, 153, 225, 327, 339], 3272493/10^8, 227730950/10^8⟩
theorem cell5555_ok : cell5555.linearCheck = true ∨ cell5555.check = true :=
  Or.inl (by decide +kernel)

def cell5556 : QuadraticCell :=
  ⟨96, ![22, 25, 37, 54, 57], ![135, 153, 225, 327, 345], 3272493/10^8, 221262245/10^8⟩
theorem cell5556_ok : cell5556.linearCheck = true ∨ cell5556.check = true :=
  Or.inl (by decide +kernel)

def cell5557 : QuadraticCell :=
  ⟨96, ![22, 25, 37, 55, 56], ![135, 153, 225, 333, 339], 3272493/10^8, 221450059/10^8⟩
theorem cell5557_ok : cell5557.linearCheck = true ∨ cell5557.check = true :=
  Or.inl (by decide +kernel)

def cell5558 : QuadraticCell :=
  ⟨96, ![22, 25, 37, 55, 57], ![135, 153, 225, 333, 345], 3272493/10^8, 214989848/10^8⟩
theorem cell5558_ok : cell5558.linearCheck = true ∨ cell5558.check = true :=
  Or.inl (by decide +kernel)

def cell5559 : QuadraticCell :=
  ⟨96, ![22, 25, 38, 54, 56], ![135, 153, 231, 327, 339], 3272493/10^8, 226665265/10^8⟩
theorem cell5559_ok : cell5559.linearCheck = true ∨ cell5559.check = true :=
  Or.inl (by decide +kernel)

def cell5560 : QuadraticCell :=
  ⟨96, ![22, 25, 38, 54, 57], ![135, 153, 231, 327, 345], 3272493/10^8, 220227762/10^8⟩
theorem cell5560_ok : cell5560.linearCheck = true ∨ cell5560.check = true :=
  Or.inl (by decide +kernel)

def cell5561 : QuadraticCell :=
  ⟨96, ![22, 25, 38, 55, 56], ![135, 153, 231, 333, 339], 3272493/10^8, 220439934/10^8⟩
theorem cell5561_ok : cell5561.linearCheck = true ∨ cell5561.check = true :=
  Or.inl (by decide +kernel)

def cell5562 : QuadraticCell :=
  ⟨96, ![22, 25, 38, 55, 57], ![135, 153, 231, 333, 345], 3272493/10^8, 214013551/10^8⟩
theorem cell5562_ok : cell5562.linearCheck = true ∨ cell5562.check = true :=
  Or.inl (by decide +kernel)

def cell5563 : QuadraticCell :=
  ⟨96, ![22, 25, 39, 54, 56], ![135, 153, 237, 327, 339], 3272493/10^8, 225361107/10^8⟩
theorem cell5563_ok : cell5563.linearCheck = true ∨ cell5563.check = true :=
  Or.inl (by decide +kernel)

def cell5564 : QuadraticCell :=
  ⟨96, ![22, 25, 39, 54, 57], ![135, 153, 237, 327, 345], 3272493/10^8, 218960105/10^8⟩
theorem cell5564_ok : cell5564.linearCheck = true ∨ cell5564.check = true :=
  Or.inl (by decide +kernel)

def cell5565 : QuadraticCell :=
  ⟨96, ![22, 25, 39, 55, 56], ![135, 153, 237, 333, 339], 3272493/10^8, 219196424/10^8⟩
theorem cell5565_ok : cell5565.linearCheck = true ∨ cell5565.check = true :=
  Or.inl (by decide +kernel)

def cell5566 : QuadraticCell :=
  ⟨96, ![22, 25, 39, 55, 57], ![135, 153, 237, 333, 345], 3272493/10^8, 212809496/10^8⟩
theorem cell5566_ok : cell5566.linearCheck = true ∨ cell5566.check = true :=
  Or.inl (by decide +kernel)

def cell5567 : QuadraticCell :=
  ⟨96, ![23, 23, 32, 54, 55], ![141, 141, 195, 327, 333], 3272493/10^8, 233098062/10^8⟩
theorem cell5567_ok : cell5567.linearCheck = true ∨ cell5567.check = true :=
  Or.inr (by decide +kernel)

def cell5568 : QuadraticCell :=
  ⟨96, ![23, 23, 32, 55, 55], ![141, 141, 195, 333, 333], 3272493/10^8, 226595378/10^8⟩
theorem cell5568_ok : cell5568.linearCheck = true ∨ cell5568.check = true :=
  Or.inl (by decide +kernel)

def cell5569 : QuadraticCell :=
  ⟨96, ![23, 23, 33, 54, 55], ![141, 141, 201, 327, 333], 3272493/10^8, 233057080/10^8⟩
theorem cell5569_ok : cell5569.linearCheck = true ∨ cell5569.check = true :=
  Or.inr (by decide +kernel)

def cell5570 : QuadraticCell :=
  ⟨96, ![23, 23, 33, 55, 55], ![141, 141, 201, 333, 333], 3272493/10^8, 226577890/10^8⟩
theorem cell5570_ok : cell5570.linearCheck = true ∨ cell5570.check = true :=
  Or.inl (by decide +kernel)

def cell5571 : QuadraticCell :=
  ⟨96, ![23, 23, 34, 54, 55], ![141, 141, 207, 327, 333], 3272493/10^8, 232771575/10^8⟩
theorem cell5571_ok : cell5571.linearCheck = true ∨ cell5571.check = true :=
  Or.inr (by decide +kernel)

def cell5572 : QuadraticCell :=
  ⟨96, ![23, 23, 34, 55, 55], ![141, 141, 207, 333, 333], 3272493/10^8, 226321126/10^8⟩
theorem cell5572_ok : cell5572.linearCheck = true ∨ cell5572.check = true :=
  Or.inl (by decide +kernel)

def cell5573 : QuadraticCell :=
  ⟨96, ![23, 23, 35, 54, 55], ![141, 141, 213, 327, 333], 3272493/10^8, 232241874/10^8⟩
theorem cell5573_ok : cell5573.linearCheck = true ∨ cell5573.check = true :=
  Or.inr (by decide +kernel)

def cell5574 : QuadraticCell :=
  ⟨96, ![23, 23, 35, 55, 55], ![141, 141, 213, 333, 333], 3272493/10^8, 225825374/10^8⟩
theorem cell5574_ok : cell5574.linearCheck = true ∨ cell5574.check = true :=
  Or.inl (by decide +kernel)

def cell5575 : QuadraticCell :=
  ⟨96, ![23, 23, 36, 54, 55], ![141, 141, 219, 327, 333], 3272493/10^8, 231468576/10^8⟩
theorem cell5575_ok : cell5575.linearCheck = true ∨ cell5575.check = true :=
  Or.inr (by decide +kernel)

def cell5576 : QuadraticCell :=
  ⟨96, ![23, 23, 36, 55, 55], ![141, 141, 219, 333, 333], 3272493/10^8, 225091187/10^8⟩
theorem cell5576_ok : cell5576.linearCheck = true ∨ cell5576.check = true :=
  Or.inl (by decide +kernel)

def cell5577 : QuadraticCell :=
  ⟨96, ![23, 23, 37, 54, 55], ![141, 141, 225, 327, 333], 3272493/10^8, 230452561/10^8⟩
theorem cell5577_ok : cell5577.linearCheck = true ∨ cell5577.check = true :=
  Or.inr (by decide +kernel)

def cell5578 : QuadraticCell :=
  ⟨96, ![23, 23, 37, 55, 55], ![141, 141, 225, 333, 333], 3272493/10^8, 224119383/10^8⟩
theorem cell5578_ok : cell5578.linearCheck = true ∨ cell5578.check = true :=
  Or.inl (by decide +kernel)

def cell5579 : QuadraticCell :=
  ⟨96, ![23, 23, 38, 54, 55], ![141, 141, 231, 327, 333], 3272493/10^8, 229194987/10^8⟩
theorem cell5579_ok : cell5579.linearCheck = true ∨ cell5579.check = true :=
  Or.inr (by decide +kernel)

def cell5580 : QuadraticCell :=
  ⟨96, ![23, 23, 38, 55, 55], ![141, 141, 231, 333, 333], 3272493/10^8, 222911050/10^8⟩
theorem cell5580_ok : cell5580.linearCheck = true ∨ cell5580.check = true :=
  Or.inl (by decide +kernel)

def cell5581 : QuadraticCell :=
  ⟨96, ![23, 23, 39, 54, 55], ![141, 141, 237, 327, 333], 3272493/10^8, 227697285/10^8⟩
theorem cell5581_ok : cell5581.linearCheck = true ∨ cell5581.check = true :=
  Or.inl (by decide +kernel)

def cell5582 : QuadraticCell :=
  ⟨96, ![23, 23, 39, 55, 55], ![141, 141, 237, 333, 333], 3272493/10^8, 221467535/10^8⟩
theorem cell5582_ok : cell5582.linearCheck = true ∨ cell5582.check = true :=
  Or.inl (by decide +kernel)

def cell5583 : QuadraticCell :=
  ⟨96, ![23, 24, 34, 54, 56], ![141, 147, 207, 327, 339], 3272493/10^8, 230166919/10^8⟩
theorem cell5583_ok : cell5583.linearCheck = true ∨ cell5583.check = true :=
  Or.inr (by decide +kernel)

def cell5584 : QuadraticCell :=
  ⟨96, ![23, 24, 34, 54, 57], ![141, 147, 207, 327, 345], 3272493/10^8, 223635951/10^8⟩
theorem cell5584_ok : cell5584.linearCheck = true ∨ cell5584.check = true :=
  Or.inl (by decide +kernel)

def cell5585 : QuadraticCell :=
  ⟨96, ![23, 24, 34, 55, 56], ![141, 147, 207, 333, 339], 3272493/10^8, 223747708/10^8⟩
theorem cell5585_ok : cell5585.linearCheck = true ∨ cell5585.check = true :=
  Or.inl (by decide +kernel)

def cell5586 : QuadraticCell :=
  ⟨96, ![23, 24, 34, 55, 57], ![141, 147, 207, 333, 345], 3272493/10^8, 217219188/10^8⟩
theorem cell5586_ok : cell5586.linearCheck = true ∨ cell5586.check = true :=
  Or.inl (by decide +kernel)

def cell5587 : QuadraticCell :=
  ⟨96, ![23, 24, 35, 54, 56], ![141, 147, 213, 327, 339], 3272493/10^8, 229807724/10^8⟩
theorem cell5587_ok : cell5587.linearCheck = true ∨ cell5587.check = true :=
  Or.inr (by decide +kernel)

def cell5588 : QuadraticCell :=
  ⟨96, ![23, 24, 35, 54, 57], ![141, 147, 213, 327, 345], 3272493/10^8, 223291283/10^8⟩
theorem cell5588_ok : cell5588.linearCheck = true ∨ cell5588.check = true :=
  Or.inl (by decide +kernel)

def cell5589 : QuadraticCell :=
  ⟨96, ![23, 24, 35, 55, 56], ![141, 147, 213, 333, 339], 3272493/10^8, 223427802/10^8⟩
theorem cell5589_ok : cell5589.linearCheck = true ∨ cell5589.check = true :=
  Or.inl (by decide +kernel)

def cell5590 : QuadraticCell :=
  ⟨96, ![23, 24, 35, 55, 57], ![141, 147, 213, 333, 345], 3272493/10^8, 216915421/10^8⟩
theorem cell5590_ok : cell5590.linearCheck = true ∨ cell5590.check = true :=
  Or.inl (by decide +kernel)

def cell5591 : QuadraticCell :=
  ⟨96, ![23, 24, 36, 54, 56], ![141, 147, 219, 327, 339], 3272493/10^8, 229206738/10^8⟩
theorem cell5591_ok : cell5591.linearCheck = true ∨ cell5591.check = true :=
  Or.inr (by decide +kernel)

def cell5592 : QuadraticCell :=
  ⟨96, ![23, 24, 36, 54, 57], ![141, 147, 219, 327, 345], 3272493/10^8, 222710223/10^8⟩
theorem cell5592_ok : cell5592.linearCheck = true ∨ cell5592.check = true :=
  Or.inl (by decide +kernel)

def cell5593 : QuadraticCell :=
  ⟨96, ![23, 24, 36, 55, 56], ![141, 147, 219, 333, 339], 3272493/10^8, 222871376/10^8⟩
theorem cell5593_ok : cell5593.linearCheck = true ∨ cell5593.check = true :=
  Or.inl (by decide +kernel)

def cell5594 : QuadraticCell :=
  ⟨96, ![23, 24, 36, 55, 57], ![141, 147, 219, 333, 345], 3272493/10^8, 216380858/10^8⟩
theorem cell5594_ok : cell5594.linearCheck = true ∨ cell5594.check = true :=
  Or.inl (by decide +kernel)

def cell5595 : QuadraticCell :=
  ⟨96, ![23, 24, 37, 54, 56], ![141, 147, 225, 327, 339], 3272493/10^8, 228364637/10^8⟩
theorem cell5595_ok : cell5595.linearCheck = true ∨ cell5595.check = true :=
  Or.inl (by decide +kernel)

def cell5596 : QuadraticCell :=
  ⟨96, ![23, 24, 37, 54, 57], ![141, 147, 225, 327, 345], 3272493/10^8, 221893417/10^8⟩
theorem cell5596_ok : cell5596.linearCheck = true ∨ cell5596.check = true :=
  Or.inl (by decide +kernel)

def cell5597 : QuadraticCell :=
  ⟨96, ![23, 24, 37, 55, 56], ![141, 147, 225, 333, 339], 3272493/10^8, 222079047/10^8⟩
theorem cell5597_ok : cell5597.linearCheck = true ∨ cell5597.check = true :=
  Or.inl (by decide +kernel)

def cell5598 : QuadraticCell :=
  ⟨96, ![23, 24, 37, 55, 57], ![141, 147, 225, 333, 345], 3272493/10^8, 215616082/10^8⟩
theorem cell5598_ok : cell5598.linearCheck = true ∨ cell5598.check = true :=
  Or.inl (by decide +kernel)

def cell5599 : QuadraticCell :=
  ⟨96, ![23, 24, 38, 54, 56], ![141, 147, 231, 327, 339], 3272493/10^8, 227282372/10^8⟩
theorem cell5599_ok : cell5599.linearCheck = true ∨ cell5599.check = true :=
  Or.inl (by decide +kernel)

def cell5600 : QuadraticCell :=
  ⟨96, ![23, 24, 38, 54, 57], ![141, 147, 231, 327, 345], 3272493/10^8, 220841769/10^8⟩
theorem cell5600_ok : cell5600.linearCheck = true ∨ cell5600.check = true :=
  Or.inl (by decide +kernel)

def cell5601 : QuadraticCell :=
  ⟨96, ![23, 24, 38, 55, 56], ![141, 147, 231, 333, 339], 3272493/10^8, 221051694/10^8⟩
theorem cell5601_ok : cell5601.linearCheck = true ∨ cell5601.check = true :=
  Or.inl (by decide +kernel)

def cell5602 : QuadraticCell :=
  ⟨96, ![23, 24, 38, 55, 57], ![141, 147, 231, 333, 345], 3272493/10^8, 214621928/10^8⟩
theorem cell5602_ok : cell5602.linearCheck = true ∨ cell5602.check = true :=
  Or.inl (by decide +kernel)

def cell5603 : QuadraticCell :=
  ⟨96, ![23, 24, 39, 54, 56], ![141, 147, 237, 327, 339], 3272493/10^8, 225961165/10^8⟩
theorem cell5603_ok : cell5603.linearCheck = true ∨ cell5603.check = true :=
  Or.inl (by decide +kernel)

def cell5604 : QuadraticCell :=
  ⟨96, ![23, 24, 39, 54, 57], ![141, 147, 237, 327, 345], 3272493/10^8, 219556445/10^8⟩
theorem cell5604_ok : cell5604.linearCheck = true ∨ cell5604.check = true :=
  Or.inl (by decide +kernel)

def cell5605 : QuadraticCell :=
  ⟨96, ![23, 24, 39, 55, 56], ![141, 147, 237, 333, 339], 3272493/10^8, 219790456/10^8⟩
theorem cell5605_ok : cell5605.linearCheck = true ∨ cell5605.check = true :=
  Or.inl (by decide +kernel)

def cell5606 : QuadraticCell :=
  ⟨96, ![23, 24, 39, 55, 57], ![141, 147, 237, 333, 345], 3272493/10^8, 213399483/10^8⟩
theorem cell5606_ok : cell5606.linearCheck = true ∨ cell5606.check = true :=
  Or.inl (by decide +kernel)

def cell5607 : QuadraticCell :=
  ⟨96, ![23, 25, 34, 54, 56], ![141, 153, 207, 327, 339], 3272493/10^8, 233846101/10^8⟩
theorem cell5607_ok : cell5607.linearCheck = true ∨ cell5607.check = true :=
  Or.inr (by decide +kernel)

def cell5608 : QuadraticCell :=
  ⟨96, ![23, 25, 34, 54, 57], ![141, 153, 207, 327, 345], 3272493/10^8, 227326650/10^8⟩
theorem cell5608_ok : cell5608.linearCheck = true ∨ cell5608.check = true :=
  Or.inl (by decide +kernel)

def cell5609 : QuadraticCell :=
  ⟨96, ![23, 25, 34, 55, 56], ![141, 153, 207, 333, 339], 3272493/10^8, 227458681/10^8⟩
theorem cell5609_ok : cell5609.linearCheck = true ∨ cell5609.check = true :=
  Or.inl (by decide +kernel)

def cell5610 : QuadraticCell :=
  ⟨96, ![23, 25, 34, 55, 57], ![141, 153, 207, 333, 345], 3272493/10^8, 220942908/10^8⟩
theorem cell5610_ok : cell5610.linearCheck = true ∨ cell5610.check = true :=
  Or.inl (by decide +kernel)

def cell5611 : QuadraticCell :=
  ⟨96, ![23, 25, 35, 54, 56], ![141, 153, 213, 327, 339], 3272493/10^8, 233638019/10^8⟩
theorem cell5611_ok : cell5611.linearCheck = true ∨ cell5611.check = true :=
  Or.inr (by decide +kernel)

def cell5612 : QuadraticCell :=
  ⟨96, ![23, 25, 35, 54, 57], ![141, 153, 213, 327, 345], 3272493/10^8, 227137204/10^8⟩
theorem cell5612_ok : cell5612.linearCheck = true ∨ cell5612.check = true :=
  Or.inl (by decide +kernel)

def cell5613 : QuadraticCell :=
  ⟨96, ![23, 25, 35, 55, 56], ![141, 153, 213, 333, 339], 3272493/10^8, 227293516/10^8⟩
theorem cell5613_ok : cell5613.linearCheck = true ∨ cell5613.check = true :=
  Or.inl (by decide +kernel)

def cell5614 : QuadraticCell :=
  ⟨96, ![23, 25, 35, 55, 57], ![141, 153, 213, 333, 345], 3272493/10^8, 220798184/10^8⟩
theorem cell5614_ok : cell5614.linearCheck = true ∨ cell5614.check = true :=
  Or.inl (by decide +kernel)

def cell5615 : QuadraticCell :=
  ⟨96, ![23, 25, 36, 54, 56], ![141, 153, 219, 327, 339], 3272493/10^8, 233185017/10^8⟩
theorem cell5615_ok : cell5615.linearCheck = true ∨ cell5615.check = true :=
  Or.inr (by decide +kernel)

def cell5616 : QuadraticCell :=
  ⟨96, ![23, 25, 36, 54, 57], ![141, 153, 219, 327, 345], 3272493/10^8, 226708063/10^8⟩
theorem cell5616_ok : cell5616.linearCheck = true ∨ cell5616.check = true :=
  Or.inl (by decide +kernel)

def cell5617 : QuadraticCell :=
  ⟨96, ![23, 25, 36, 55, 56], ![141, 153, 219, 333, 339], 3272493/10^8, 226888518/10^8⟩
theorem cell5617_ok : cell5617.linearCheck = true ∨ cell5617.check = true :=
  Or.inl (by decide +kernel)

def cell5618 : QuadraticCell :=
  ⟨96, ![23, 25, 36, 55, 57], ![141, 153, 219, 333, 345], 3272493/10^8, 220419155/10^8⟩
theorem cell5618_ok : cell5618.linearCheck = true ∨ cell5618.check = true :=
  Or.inl (by decide +kernel)

def cell5619 : QuadraticCell :=
  ⟨96, ![23, 25, 37, 54, 56], ![141, 153, 225, 327, 339], 3272493/10^8, 232487612/10^8⟩
theorem cell5619_ok : cell5619.linearCheck = true ∨ cell5619.check = true :=
  Or.inr (by decide +kernel)

def cell5620 : QuadraticCell :=
  ⟨96, ![23, 25, 37, 54, 57], ![141, 153, 225, 327, 345], 3272493/10^8, 226039708/10^8⟩
theorem cell5620_ok : cell5620.linearCheck = true ∨ cell5620.check = true :=
  Or.inl (by decide +kernel)

def cell5621 : QuadraticCell :=
  ⟨96, ![23, 25, 37, 55, 56], ![141, 153, 225, 333, 339], 3272493/10^8, 226244142/10^8⟩
theorem cell5621_ok : cell5621.linearCheck = true ∨ cell5621.check = true :=
  Or.inl (by decide +kernel)

def cell5622 : QuadraticCell :=
  ⟨96, ![23, 25, 37, 55, 57], ![141, 153, 225, 333, 345], 3272493/10^8, 219806236/10^8⟩
theorem cell5622_ok : cell5622.linearCheck = true ∨ cell5622.check = true :=
  Or.inl (by decide +kernel)

def cell5623 : QuadraticCell :=
  ⟨96, ![23, 25, 38, 54, 56], ![141, 153, 231, 327, 339], 3272493/10^8, 231546600/10^8⟩
theorem cell5623_ok : cell5623.linearCheck = true ∨ cell5623.check = true :=
  Or.inr (by decide +kernel)

def cell5624 : QuadraticCell :=
  ⟨96, ![23, 25, 38, 54, 57], ![141, 153, 231, 327, 345], 3272493/10^8, 225132886/10^8⟩
theorem cell5624_ok : cell5624.linearCheck = true ∨ cell5624.check = true :=
  Or.inl (by decide +kernel)

def cell5625 : QuadraticCell :=
  ⟨96, ![23, 25, 38, 55, 56], ![141, 153, 231, 333, 339], 3272493/10^8, 225361107/10^8⟩
theorem cell5625_ok : cell5625.linearCheck = true ∨ cell5625.check = true :=
  Or.inl (by decide +kernel)

def cell5626 : QuadraticCell :=
  ⟨96, ![23, 25, 38, 55, 57], ![141, 153, 231, 333, 345], 3272493/10^8, 218960105/10^8⟩
theorem cell5626_ok : cell5626.linearCheck = true ∨ cell5626.check = true :=
  Or.inl (by decide +kernel)

def cell5627 : QuadraticCell :=
  ⟨96, ![23, 25, 39, 54, 56], ![141, 153, 237, 327, 339], 3272493/10^8, 230363051/10^8⟩
theorem cell5627_ok : cell5627.linearCheck = true ∨ cell5627.check = true :=
  Or.inr (by decide +kernel)

def cell5628 : QuadraticCell :=
  ⟨96, ![23, 25, 39, 54, 57], ![141, 153, 237, 327, 345], 3272493/10^8, 223988611/10^8⟩
theorem cell5628_ok : cell5628.linearCheck = true ∨ cell5628.check = true :=
  Or.inl (by decide +kernel)

def cell5629 : QuadraticCell :=
  ⟨96, ![23, 25, 39, 55, 56], ![141, 153, 237, 333, 339], 3272493/10^8, 224240401/10^8⟩
theorem cell5629_ok : cell5629.linearCheck = true ∨ cell5629.check = true :=
  Or.inl (by decide +kernel)

def cell5630 : QuadraticCell :=
  ⟨96, ![23, 25, 39, 55, 57], ![141, 153, 237, 333, 345], 3272493/10^8, 217881690/10^8⟩
theorem cell5630_ok : cell5630.linearCheck = true ∨ cell5630.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell5376, cell5377, cell5378, cell5379, cell5380, cell5381, cell5382, cell5383, cell5384, cell5385, cell5386, cell5387]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5376_ok
  · exact cell5377_ok
  · exact cell5378_ok
  · exact cell5379_ok
  · exact cell5380_ok
  · exact cell5381_ok
  · exact cell5382_ok
  · exact cell5383_ok
  · exact cell5384_ok
  · exact cell5385_ok
  · exact cell5386_ok
  · exact cell5387_ok

def part1 : List QuadraticCell := [cell5388, cell5389, cell5390, cell5391, cell5392, cell5393, cell5394, cell5395, cell5396, cell5397, cell5398, cell5399]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5388_ok
  · exact cell5389_ok
  · exact cell5390_ok
  · exact cell5391_ok
  · exact cell5392_ok
  · exact cell5393_ok
  · exact cell5394_ok
  · exact cell5395_ok
  · exact cell5396_ok
  · exact cell5397_ok
  · exact cell5398_ok
  · exact cell5399_ok

def part2 : List QuadraticCell := [cell5400, cell5401, cell5402, cell5403, cell5404, cell5405, cell5406, cell5407, cell5408, cell5409, cell5410, cell5411]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5400_ok
  · exact cell5401_ok
  · exact cell5402_ok
  · exact cell5403_ok
  · exact cell5404_ok
  · exact cell5405_ok
  · exact cell5406_ok
  · exact cell5407_ok
  · exact cell5408_ok
  · exact cell5409_ok
  · exact cell5410_ok
  · exact cell5411_ok

def part3 : List QuadraticCell := [cell5412, cell5413, cell5414, cell5415, cell5416, cell5417, cell5418, cell5419, cell5420, cell5421, cell5422, cell5423]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5412_ok
  · exact cell5413_ok
  · exact cell5414_ok
  · exact cell5415_ok
  · exact cell5416_ok
  · exact cell5417_ok
  · exact cell5418_ok
  · exact cell5419_ok
  · exact cell5420_ok
  · exact cell5421_ok
  · exact cell5422_ok
  · exact cell5423_ok

def part4 : List QuadraticCell := [cell5424, cell5425, cell5426, cell5427, cell5428, cell5429, cell5430, cell5431, cell5432, cell5433, cell5434, cell5435]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5424_ok
  · exact cell5425_ok
  · exact cell5426_ok
  · exact cell5427_ok
  · exact cell5428_ok
  · exact cell5429_ok
  · exact cell5430_ok
  · exact cell5431_ok
  · exact cell5432_ok
  · exact cell5433_ok
  · exact cell5434_ok
  · exact cell5435_ok

def part5 : List QuadraticCell := [cell5436, cell5437, cell5438, cell5439, cell5440, cell5441, cell5442, cell5443, cell5444, cell5445, cell5446, cell5447]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5436_ok
  · exact cell5437_ok
  · exact cell5438_ok
  · exact cell5439_ok
  · exact cell5440_ok
  · exact cell5441_ok
  · exact cell5442_ok
  · exact cell5443_ok
  · exact cell5444_ok
  · exact cell5445_ok
  · exact cell5446_ok
  · exact cell5447_ok

def part6 : List QuadraticCell := [cell5448, cell5449, cell5450, cell5451, cell5452, cell5453, cell5454, cell5455, cell5456, cell5457, cell5458, cell5459]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5448_ok
  · exact cell5449_ok
  · exact cell5450_ok
  · exact cell5451_ok
  · exact cell5452_ok
  · exact cell5453_ok
  · exact cell5454_ok
  · exact cell5455_ok
  · exact cell5456_ok
  · exact cell5457_ok
  · exact cell5458_ok
  · exact cell5459_ok

def part7 : List QuadraticCell := [cell5460, cell5461, cell5462, cell5463, cell5464, cell5465, cell5466, cell5467, cell5468, cell5469, cell5470, cell5471]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5460_ok
  · exact cell5461_ok
  · exact cell5462_ok
  · exact cell5463_ok
  · exact cell5464_ok
  · exact cell5465_ok
  · exact cell5466_ok
  · exact cell5467_ok
  · exact cell5468_ok
  · exact cell5469_ok
  · exact cell5470_ok
  · exact cell5471_ok

def part8 : List QuadraticCell := [cell5472, cell5473, cell5474, cell5475, cell5476, cell5477, cell5478, cell5479, cell5480, cell5481, cell5482, cell5483]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5472_ok
  · exact cell5473_ok
  · exact cell5474_ok
  · exact cell5475_ok
  · exact cell5476_ok
  · exact cell5477_ok
  · exact cell5478_ok
  · exact cell5479_ok
  · exact cell5480_ok
  · exact cell5481_ok
  · exact cell5482_ok
  · exact cell5483_ok

def part9 : List QuadraticCell := [cell5484, cell5485, cell5486, cell5487, cell5488, cell5489, cell5490, cell5491, cell5492, cell5493, cell5494, cell5495]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5484_ok
  · exact cell5485_ok
  · exact cell5486_ok
  · exact cell5487_ok
  · exact cell5488_ok
  · exact cell5489_ok
  · exact cell5490_ok
  · exact cell5491_ok
  · exact cell5492_ok
  · exact cell5493_ok
  · exact cell5494_ok
  · exact cell5495_ok

def part10 : List QuadraticCell := [cell5496, cell5497, cell5498, cell5499, cell5500, cell5501, cell5502, cell5503, cell5504, cell5505, cell5506, cell5507]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5496_ok
  · exact cell5497_ok
  · exact cell5498_ok
  · exact cell5499_ok
  · exact cell5500_ok
  · exact cell5501_ok
  · exact cell5502_ok
  · exact cell5503_ok
  · exact cell5504_ok
  · exact cell5505_ok
  · exact cell5506_ok
  · exact cell5507_ok

def part11 : List QuadraticCell := [cell5508, cell5509, cell5510, cell5511, cell5512, cell5513, cell5514, cell5515, cell5516, cell5517, cell5518, cell5519]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5508_ok
  · exact cell5509_ok
  · exact cell5510_ok
  · exact cell5511_ok
  · exact cell5512_ok
  · exact cell5513_ok
  · exact cell5514_ok
  · exact cell5515_ok
  · exact cell5516_ok
  · exact cell5517_ok
  · exact cell5518_ok
  · exact cell5519_ok

def part12 : List QuadraticCell := [cell5520, cell5521, cell5522, cell5523, cell5524, cell5525, cell5526, cell5527, cell5528, cell5529, cell5530, cell5531]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5520_ok
  · exact cell5521_ok
  · exact cell5522_ok
  · exact cell5523_ok
  · exact cell5524_ok
  · exact cell5525_ok
  · exact cell5526_ok
  · exact cell5527_ok
  · exact cell5528_ok
  · exact cell5529_ok
  · exact cell5530_ok
  · exact cell5531_ok

def part13 : List QuadraticCell := [cell5532, cell5533, cell5534, cell5535, cell5536, cell5537, cell5538, cell5539, cell5540, cell5541, cell5542, cell5543]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5532_ok
  · exact cell5533_ok
  · exact cell5534_ok
  · exact cell5535_ok
  · exact cell5536_ok
  · exact cell5537_ok
  · exact cell5538_ok
  · exact cell5539_ok
  · exact cell5540_ok
  · exact cell5541_ok
  · exact cell5542_ok
  · exact cell5543_ok

def part14 : List QuadraticCell := [cell5544, cell5545, cell5546, cell5547, cell5548, cell5549, cell5550, cell5551, cell5552, cell5553, cell5554, cell5555]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5544_ok
  · exact cell5545_ok
  · exact cell5546_ok
  · exact cell5547_ok
  · exact cell5548_ok
  · exact cell5549_ok
  · exact cell5550_ok
  · exact cell5551_ok
  · exact cell5552_ok
  · exact cell5553_ok
  · exact cell5554_ok
  · exact cell5555_ok

def part15 : List QuadraticCell := [cell5556, cell5557, cell5558, cell5559, cell5560, cell5561, cell5562, cell5563, cell5564, cell5565, cell5566, cell5567]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5556_ok
  · exact cell5557_ok
  · exact cell5558_ok
  · exact cell5559_ok
  · exact cell5560_ok
  · exact cell5561_ok
  · exact cell5562_ok
  · exact cell5563_ok
  · exact cell5564_ok
  · exact cell5565_ok
  · exact cell5566_ok
  · exact cell5567_ok

def part16 : List QuadraticCell := [cell5568, cell5569, cell5570, cell5571, cell5572, cell5573, cell5574, cell5575, cell5576, cell5577, cell5578, cell5579]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5568_ok
  · exact cell5569_ok
  · exact cell5570_ok
  · exact cell5571_ok
  · exact cell5572_ok
  · exact cell5573_ok
  · exact cell5574_ok
  · exact cell5575_ok
  · exact cell5576_ok
  · exact cell5577_ok
  · exact cell5578_ok
  · exact cell5579_ok

def part17 : List QuadraticCell := [cell5580, cell5581, cell5582, cell5583, cell5584, cell5585, cell5586, cell5587, cell5588, cell5589, cell5590, cell5591]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5580_ok
  · exact cell5581_ok
  · exact cell5582_ok
  · exact cell5583_ok
  · exact cell5584_ok
  · exact cell5585_ok
  · exact cell5586_ok
  · exact cell5587_ok
  · exact cell5588_ok
  · exact cell5589_ok
  · exact cell5590_ok
  · exact cell5591_ok

def part18 : List QuadraticCell := [cell5592, cell5593, cell5594, cell5595, cell5596, cell5597, cell5598, cell5599, cell5600, cell5601, cell5602, cell5603]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5592_ok
  · exact cell5593_ok
  · exact cell5594_ok
  · exact cell5595_ok
  · exact cell5596_ok
  · exact cell5597_ok
  · exact cell5598_ok
  · exact cell5599_ok
  · exact cell5600_ok
  · exact cell5601_ok
  · exact cell5602_ok
  · exact cell5603_ok

def part19 : List QuadraticCell := [cell5604, cell5605, cell5606, cell5607, cell5608, cell5609, cell5610, cell5611, cell5612, cell5613, cell5614, cell5615]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5604_ok
  · exact cell5605_ok
  · exact cell5606_ok
  · exact cell5607_ok
  · exact cell5608_ok
  · exact cell5609_ok
  · exact cell5610_ok
  · exact cell5611_ok
  · exact cell5612_ok
  · exact cell5613_ok
  · exact cell5614_ok
  · exact cell5615_ok

def part20 : List QuadraticCell := [cell5616, cell5617, cell5618, cell5619, cell5620, cell5621, cell5622, cell5623, cell5624, cell5625, cell5626, cell5627]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell5616_ok
  · exact cell5617_ok
  · exact cell5618_ok
  · exact cell5619_ok
  · exact cell5620_ok
  · exact cell5621_ok
  · exact cell5622_ok
  · exact cell5623_ok
  · exact cell5624_ok
  · exact cell5625_ok
  · exact cell5626_ok
  · exact cell5627_ok

def part21 : List QuadraticCell := [cell5628, cell5629, cell5630]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact cell5628_ok
  · exact cell5629_ok
  · exact cell5630_ok

def groups : List (List QuadraticCell) := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21]
theorem all_physical (c : QuadraticCell) (h : c ∈ groups.flatten) (θ : Fin 5 → ℝ)
    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by
  apply c.physical_either _ θ hθ
  obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp h
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0_ok c hc
  · exact part1_ok c hc
  · exact part2_ok c hc
  · exact part3_ok c hc
  · exact part4_ok c hc
  · exact part5_ok c hc
  · exact part6_ok c hc
  · exact part7_ok c hc
  · exact part8_ok c hc
  · exact part9_ok c hc
  · exact part10_ok c hc
  · exact part11_ok c hc
  · exact part12_ok c hc
  · exact part13_ok c hc
  · exact part14_ok c hc
  · exact part15_ok c hc
  · exact part16_ok c hc
  · exact part17_ok c hc
  · exact part18_ok c hc
  · exact part19_ok c hc
  · exact part20_ok c hc
  · exact part21_ok c hc
run_cmd
  for ax in (← Lean.collectAxioms ``all_physical) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the physical profile batch: {ax}"
end Profiles96_5376_5631
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles96_5376_5631.all_physical
