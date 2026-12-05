module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles96_0_384

def cell0 : QuadraticCell :=
  ⟨96, ![0, 8, 12, 44, 45], ![3, 51, 75, 267, 273], 3272493/10^8, 230105530/10^8⟩
theorem cell0_ok : cell0.linearCheck = true ∨ cell0.check = true :=
  Or.inr (by decide +kernel)

def cell1 : QuadraticCell :=
  ⟨96, ![0, 8, 12, 45, 45], ![3, 51, 75, 273, 273], 3272493/10^8, 224572473/10^8⟩
theorem cell1_ok : cell1.linearCheck = true ∨ cell1.check = true :=
  Or.inl (by decide +kernel)

def cell2 : QuadraticCell :=
  ⟨96, ![0, 8, 13, 44, 45], ![3, 51, 81, 267, 273], 3272493/10^8, 229989287/10^8⟩
theorem cell2_ok : cell2.linearCheck = true ∨ cell2.check = true :=
  Or.inr (by decide +kernel)

def cell3 : QuadraticCell :=
  ⟨96, ![0, 8, 13, 45, 45], ![3, 51, 81, 273, 273], 3272493/10^8, 224357953/10^8⟩
theorem cell3_ok : cell3.linearCheck = true ∨ cell3.check = true :=
  Or.inl (by decide +kernel)

def cell4 : QuadraticCell :=
  ⟨96, ![0, 8, 30, 30, 74], ![3, 51, 183, 183, 447], 3272493/10^8, 259378110/10^8⟩
theorem cell4_ok : cell4.linearCheck = true ∨ cell4.check = true :=
  Or.inr (by decide +kernel)

def cell5 : QuadraticCell :=
  ⟨96, ![0, 8, 30, 30, 75], ![3, 51, 183, 183, 453], 3272493/10^8, 265485223/10^8⟩
theorem cell5_ok : cell5.linearCheck = true ∨ cell5.check = true :=
  Or.inl (by decide +kernel)

def cell6 : QuadraticCell :=
  ⟨96, ![0, 8, 30, 30, 76], ![3, 51, 183, 183, 459], 3272493/10^8, 271748361/10^8⟩
theorem cell6_ok : cell6.linearCheck = true ∨ cell6.check = true :=
  Or.inl (by decide +kernel)

def cell7 : QuadraticCell :=
  ⟨96, ![0, 8, 30, 30, 77], ![3, 51, 183, 183, 465], 3272493/10^8, 278131083/10^8⟩
theorem cell7_ok : cell7.linearCheck = true ∨ cell7.check = true :=
  Or.inl (by decide +kernel)

def cell8 : QuadraticCell :=
  ⟨96, ![0, 8, 30, 31, 75], ![3, 51, 183, 189, 453], 3272493/10^8, 258975695/10^8⟩
theorem cell8_ok : cell8.linearCheck = true ∨ cell8.check = true :=
  Or.inr (by decide +kernel)

def cell9 : QuadraticCell :=
  ⟨96, ![0, 8, 30, 31, 76], ![3, 51, 183, 189, 459], 3272493/10^8, 265234200/10^8⟩
theorem cell9_ok : cell9.linearCheck = true ∨ cell9.check = true :=
  Or.inl (by decide +kernel)

def cell10 : QuadraticCell :=
  ⟨96, ![0, 8, 30, 31, 77], ![3, 51, 183, 189, 465], 3272493/10^8, 271613694/10^8⟩
theorem cell10_ok : cell10.linearCheck = true ∨ cell10.check = true :=
  Or.inl (by decide +kernel)

def cell11 : QuadraticCell :=
  ⟨96, ![0, 8, 31, 31, 76], ![3, 51, 189, 189, 459], 3272493/10^8, 258721537/10^8⟩
theorem cell11_ok : cell11.linearCheck = true ∨ cell11.check = true :=
  Or.inr (by decide +kernel)

def cell12 : QuadraticCell :=
  ⟨96, ![0, 8, 31, 31, 77], ![3, 51, 189, 189, 465], 3272493/10^8, 265097606/10^8⟩
theorem cell12_ok : cell12.linearCheck = true ∨ cell12.check = true :=
  Or.inl (by decide +kernel)

def cell13 : QuadraticCell :=
  ⟨96, ![0, 9, 12, 44, 45], ![3, 57, 75, 267, 273], 3272493/10^8, 231683833/10^8⟩
theorem cell13_ok : cell13.linearCheck = true ∨ cell13.check = true :=
  Or.inr (by decide +kernel)

def cell14 : QuadraticCell :=
  ⟨96, ![0, 9, 12, 45, 45], ![3, 57, 75, 273, 273], 3272493/10^8, 226055480/10^8⟩
theorem cell14_ok : cell14.linearCheck = true ∨ cell14.check = true :=
  Or.inl (by decide +kernel)

def cell15 : QuadraticCell :=
  ⟨96, ![0, 9, 13, 44, 45], ![3, 57, 81, 267, 273], 3272493/10^8, 231746932/10^8⟩
theorem cell15_ok : cell15.linearCheck = true ∨ cell15.check = true :=
  Or.inr (by decide +kernel)

def cell16 : QuadraticCell :=
  ⟨96, ![0, 9, 13, 45, 45], ![3, 57, 81, 273, 273], 3272493/10^8, 226025442/10^8⟩
theorem cell16_ok : cell16.linearCheck = true ∨ cell16.check = true :=
  Or.inl (by decide +kernel)

def cell17 : QuadraticCell :=
  ⟨96, ![0, 9, 13, 62, 62], ![3, 57, 81, 375, 375], 3272493/10^8, 229407473/10^8⟩
theorem cell17_ok : cell17.linearCheck = true ∨ cell17.check = true :=
  Or.inr (by decide +kernel)

def cell18 : QuadraticCell :=
  ⟨96, ![0, 9, 30, 30, 74], ![3, 57, 183, 183, 447], 3272493/10^8, 259324581/10^8⟩
theorem cell18_ok : cell18.linearCheck = true ∨ cell18.check = true :=
  Or.inr (by decide +kernel)

def cell19 : QuadraticCell :=
  ⟨96, ![0, 9, 30, 30, 75], ![3, 57, 183, 183, 453], 3272493/10^8, 265371181/10^8⟩
theorem cell19_ok : cell19.linearCheck = true ∨ cell19.check = true :=
  Or.inl (by decide +kernel)

def cell20 : QuadraticCell :=
  ⟨96, ![0, 9, 30, 30, 76], ![3, 57, 183, 183, 459], 3272493/10^8, 271586271/10^8⟩
theorem cell20_ok : cell20.linearCheck = true ∨ cell20.check = true :=
  Or.inl (by decide +kernel)

def cell21 : QuadraticCell :=
  ⟨96, ![0, 9, 30, 30, 77], ![3, 57, 183, 183, 465], 3272493/10^8, 277932842/10^8⟩
theorem cell21_ok : cell21.linearCheck = true ∨ cell21.check = true :=
  Or.inl (by decide +kernel)

def cell22 : QuadraticCell :=
  ⟨96, ![0, 9, 30, 31, 75], ![3, 57, 183, 189, 453], 3272493/10^8, 258880376/10^8⟩
theorem cell22_ok : cell22.linearCheck = true ∨ cell22.check = true :=
  Or.inr (by decide +kernel)

def cell23 : QuadraticCell :=
  ⟨96, ![0, 9, 30, 31, 76], ![3, 57, 183, 189, 459], 3272493/10^8, 265089213/10^8⟩
theorem cell23_ok : cell23.linearCheck = true ∨ cell23.check = true :=
  Or.inl (by decide +kernel)

def cell24 : QuadraticCell :=
  ⟨96, ![0, 9, 30, 31, 77], ![3, 57, 183, 189, 465], 3272493/10^8, 271431284/10^8⟩
theorem cell24_ok : cell24.linearCheck = true ∨ cell24.check = true :=
  Or.inl (by decide +kernel)

def cell25 : QuadraticCell :=
  ⟨96, ![0, 9, 31, 31, 76], ![3, 57, 189, 189, 459], 3272493/10^8, 258594512/10^8⟩
theorem cell25_ok : cell25.linearCheck = true ∨ cell25.check = true :=
  Or.inr (by decide +kernel)

def cell26 : QuadraticCell :=
  ⟨96, ![0, 9, 31, 31, 77], ![3, 57, 189, 189, 465], 3272493/10^8, 264931808/10^8⟩
theorem cell26_ok : cell26.linearCheck = true ∨ cell26.check = true :=
  Or.inl (by decide +kernel)

def cell27 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 42, 42], ![3, 63, 63, 255, 255], 3272493/10^8, 261251650/10^8⟩
theorem cell27_ok : cell27.linearCheck = true ∨ cell27.check = true :=
  Or.inr (by decide +kernel)

def cell28 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 42, 47], ![3, 63, 63, 255, 285], 3272493/10^8, 233166623/10^8⟩
theorem cell28_ok : cell28.linearCheck = true ∨ cell28.check = true :=
  Or.inr (by decide +kernel)

def cell29 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 43, 46], ![3, 63, 63, 261, 279], 3272493/10^8, 232255177/10^8⟩
theorem cell29_ok : cell29.linearCheck = true ∨ cell29.check = true :=
  Or.inr (by decide +kernel)

def cell30 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 43, 47], ![3, 63, 63, 261, 285], 3272493/10^8, 227248935/10^8⟩
theorem cell30_ok : cell30.linearCheck = true ∨ cell30.check = true :=
  Or.inl (by decide +kernel)

def cell31 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 44, 45], ![3, 63, 63, 267, 273], 3272493/10^8, 231801862/10^8⟩
theorem cell31_ok : cell31.linearCheck = true ∨ cell31.check = true :=
  Or.inr (by decide +kernel)

def cell32 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 45, 45], ![3, 63, 63, 273, 273], 3272493/10^8, 226272034/10^8⟩
theorem cell32_ok : cell32.linearCheck = true ∨ cell32.check = true :=
  Or.inl (by decide +kernel)

def cell33 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 60, 62], ![3, 63, 63, 363, 375], 3272493/10^8, 229214199/10^8⟩
theorem cell33_ok : cell33.linearCheck = true ∨ cell33.check = true :=
  Or.inr (by decide +kernel)

def cell34 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 62, 65], ![3, 63, 63, 375, 393], 3272493/10^8, 258501275/10^8⟩
theorem cell34_ok : cell34.linearCheck = true ∨ cell34.check = true :=
  Or.inr (by decide +kernel)

def cell35 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 63, 64], ![3, 63, 63, 381, 387], 3272493/10^8, 258201354/10^8⟩
theorem cell35_ok : cell35.linearCheck = true ∨ cell35.check = true :=
  Or.inr (by decide +kernel)

def cell36 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 63, 65], ![3, 63, 63, 381, 393], 3272493/10^8, 264476747/10^8⟩
theorem cell36_ok : cell36.linearCheck = true ∨ cell36.check = true :=
  Or.inl (by decide +kernel)

def cell37 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 64, 64], ![3, 63, 63, 387, 387], 3272493/10^8, 264343737/10^8⟩
theorem cell37_ok : cell37.linearCheck = true ∨ cell37.check = true :=
  Or.inl (by decide +kernel)

def cell38 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 64, 65], ![3, 63, 63, 387, 393], 3272493/10^8, 270634591/10^8⟩
theorem cell38_ok : cell38.linearCheck = true ∨ cell38.check = true :=
  Or.inl (by decide +kernel)

def cell39 : QuadraticCell :=
  ⟨96, ![0, 10, 10, 65, 65], ![3, 63, 63, 393, 393], 3272493/10^8, 276937169/10^8⟩
theorem cell39_ok : cell39.linearCheck = true ∨ cell39.check = true :=
  Or.inl (by decide +kernel)

def cell40 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 42, 42], ![3, 63, 69, 255, 255], 3272493/10^8, 262344921/10^8⟩
theorem cell40_ok : cell40.linearCheck = true ∨ cell40.check = true :=
  Or.inl (by decide +kernel)

def cell41 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 42, 43], ![3, 63, 69, 255, 261], 3272493/10^8, 256192711/10^8⟩
theorem cell41_ok : cell41.linearCheck = true ∨ cell41.check = true :=
  Or.inr (by decide +kernel)

def cell42 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 42, 47], ![3, 63, 69, 255, 285], 3272493/10^8, 233836569/10^8⟩
theorem cell42_ok : cell42.linearCheck = true ∨ cell42.check = true :=
  Or.inr (by decide +kernel)

def cell43 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 43, 46], ![3, 63, 69, 261, 279], 3272493/10^8, 232965816/10^8⟩
theorem cell43_ok : cell43.linearCheck = true ∨ cell43.check = true :=
  Or.inr (by decide +kernel)

def cell44 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 43, 47], ![3, 63, 69, 261, 285], 3272493/10^8, 227842322/10^8⟩
theorem cell44_ok : cell44.linearCheck = true ∨ cell44.check = true :=
  Or.inl (by decide +kernel)

def cell45 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 44, 45], ![3, 63, 69, 267, 273], 3272493/10^8, 232532998/10^8⟩
theorem cell45_ok : cell45.linearCheck = true ∨ cell45.check = true :=
  Or.inr (by decide +kernel)

def cell46 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 45, 45], ![3, 63, 69, 273, 273], 3272493/10^8, 226906124/10^8⟩
theorem cell46_ok : cell46.linearCheck = true ∨ cell46.check = true :=
  Or.inl (by decide +kernel)

def cell47 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 60, 62], ![3, 63, 69, 363, 375], 3272493/10^8, 224449680/10^8⟩
theorem cell47_ok : cell47.linearCheck = true ∨ cell47.check = true :=
  Or.inl (by decide +kernel)

def cell48 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 60, 63], ![3, 63, 69, 363, 381], 3272493/10^8, 230203370/10^8⟩
theorem cell48_ok : cell48.linearCheck = true ∨ cell48.check = true :=
  Or.inr (by decide +kernel)

def cell49 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 61, 62], ![3, 63, 69, 369, 375], 3272493/10^8, 229753374/10^8⟩
theorem cell49_ok : cell49.linearCheck = true ∨ cell49.check = true :=
  Or.inr (by decide +kernel)

def cell50 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 63, 65], ![3, 63, 69, 381, 393], 3272493/10^8, 259406786/10^8⟩
theorem cell50_ok : cell50.linearCheck = true ∨ cell50.check = true :=
  Or.inr (by decide +kernel)

def cell51 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 64, 64], ![3, 63, 69, 387, 387], 3272493/10^8, 259267367/10^8⟩
theorem cell51_ok : cell51.linearCheck = true ∨ cell51.check = true :=
  Or.inr (by decide +kernel)

def cell52 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 64, 65], ![3, 63, 69, 387, 393], 3272493/10^8, 265529498/10^8⟩
theorem cell52_ok : cell52.linearCheck = true ∨ cell52.check = true :=
  Or.inl (by decide +kernel)

def cell53 : QuadraticCell :=
  ⟨96, ![0, 10, 11, 65, 65], ![3, 63, 69, 393, 393], 3272493/10^8, 271804901/10^8⟩
theorem cell53_ok : cell53.linearCheck = true ∨ cell53.check = true :=
  Or.inl (by decide +kernel)

def cell54 : QuadraticCell :=
  ⟨96, ![0, 10, 12, 42, 42], ![3, 63, 75, 255, 255], 3272493/10^8, 263174259/10^8⟩
theorem cell54_ok : cell54.linearCheck = true ∨ cell54.check = true :=
  Or.inl (by decide +kernel)

def cell55 : QuadraticCell :=
  ⟨96, ![0, 10, 12, 42, 43], ![3, 63, 75, 255, 261], 3272493/10^8, 256968206/10^8⟩
theorem cell55_ok : cell55.linearCheck = true ∨ cell55.check = true :=
  Or.inr (by decide +kernel)

def cell56 : QuadraticCell :=
  ⟨96, ![0, 10, 12, 44, 45], ![3, 63, 75, 267, 273], 3272493/10^8, 233020271/10^8⟩
theorem cell56_ok : cell56.linearCheck = true ∨ cell56.check = true :=
  Or.inr (by decide +kernel)

def cell57 : QuadraticCell :=
  ⟨96, ![0, 10, 12, 45, 45], ![3, 63, 75, 273, 273], 3272493/10^8, 227300813/10^8⟩
theorem cell57_ok : cell57.linearCheck = true ∨ cell57.check = true :=
  Or.inl (by decide +kernel)

def cell58 : QuadraticCell :=
  ⟨96, ![0, 10, 12, 62, 62], ![3, 63, 75, 375, 375], 3272493/10^8, 230249981/10^8⟩
theorem cell58_ok : cell58.linearCheck = true ∨ cell58.check = true :=
  Or.inr (by decide +kernel)

def cell59 : QuadraticCell :=
  ⟨96, ![0, 10, 12, 64, 65], ![3, 63, 75, 387, 393], 3272493/10^8, 260224156/10^8⟩
theorem cell59_ok : cell59.linearCheck = true ∨ cell59.check = true :=
  Or.inr (by decide +kernel)

def cell60 : QuadraticCell :=
  ⟨96, ![0, 10, 12, 64, 66], ![3, 63, 75, 387, 399], 3272493/10^8, 266584946/10^8⟩
theorem cell60_ok : cell60.linearCheck = true ∨ cell60.check = true :=
  Or.inl (by decide +kernel)

def cell61 : QuadraticCell :=
  ⟨96, ![0, 10, 12, 64, 67], ![3, 63, 75, 387, 405], 3272493/10^8, 273038056/10^8⟩
theorem cell61_ok : cell61.linearCheck = true ∨ cell61.check = true :=
  Or.inl (by decide +kernel)

def cell62 : QuadraticCell :=
  ⟨96, ![0, 10, 12, 65, 65], ![3, 63, 75, 393, 393], 3272493/10^8, 266472331/10^8⟩
theorem cell62_ok : cell62.linearCheck = true ∨ cell62.check = true :=
  Or.inl (by decide +kernel)

def cell63 : QuadraticCell :=
  ⟨96, ![0, 10, 12, 65, 66], ![3, 63, 75, 393, 399], 3272493/10^8, 272844067/10^8⟩
theorem cell63_ok : cell63.linearCheck = true ∨ cell63.check = true :=
  Or.inl (by decide +kernel)

def cell64 : QuadraticCell :=
  ⟨96, ![0, 10, 12, 65, 67], ![3, 63, 75, 393, 405], 3272493/10^8, 279304569/10^8⟩
theorem cell64_ok : cell64.linearCheck = true ∨ cell64.check = true :=
  Or.inl (by decide +kernel)

def cell65 : QuadraticCell :=
  ⟨96, ![0, 10, 13, 42, 42], ![3, 63, 81, 255, 255], 3272493/10^8, 263738617/10^8⟩
theorem cell65_ok : cell65.linearCheck = true ∨ cell65.check = true :=
  Or.inl (by decide +kernel)

def cell66 : QuadraticCell :=
  ⟨96, ![0, 10, 13, 42, 43], ![3, 63, 81, 255, 261], 3272493/10^8, 257482528/10^8⟩
theorem cell66_ok : cell66.linearCheck = true ∨ cell66.check = true :=
  Or.inr (by decide +kernel)

def cell67 : QuadraticCell :=
  ⟨96, ![0, 10, 13, 44, 45], ![3, 63, 81, 267, 273], 3272493/10^8, 233263126/10^8⟩
theorem cell67_ok : cell67.linearCheck = true ∨ cell67.check = true :=
  Or.inr (by decide +kernel)

def cell68 : QuadraticCell :=
  ⟨96, ![0, 10, 13, 45, 45], ![3, 63, 81, 273, 273], 3272493/10^8, 227455661/10^8⟩
theorem cell68_ok : cell68.linearCheck = true ∨ cell68.check = true :=
  Or.inl (by decide +kernel)

def cell69 : QuadraticCell :=
  ⟨96, ![0, 10, 13, 62, 62], ![3, 63, 81, 375, 375], 3272493/10^8, 224957996/10^8⟩
theorem cell69_ok : cell69.linearCheck = true ∨ cell69.check = true :=
  Or.inl (by decide +kernel)

def cell70 : QuadraticCell :=
  ⟨96, ![0, 10, 13, 62, 63], ![3, 63, 81, 375, 381], 3272493/10^8, 230702177/10^8⟩
theorem cell70_ok : cell70.linearCheck = true ∨ cell70.check = true :=
  Or.inr (by decide +kernel)

def cell71 : QuadraticCell :=
  ⟨96, ![0, 10, 13, 64, 66], ![3, 63, 81, 387, 399], 3272493/10^8, 261068843/10^8⟩
theorem cell71_ok : cell71.linearCheck = true ∨ cell71.check = true :=
  Or.inr (by decide +kernel)

def cell72 : QuadraticCell :=
  ⟨96, ![0, 10, 13, 64, 67], ![3, 63, 81, 387, 405], 3272493/10^8, 267507129/10^8⟩
theorem cell72_ok : cell72.linearCheck = true ∨ cell72.check = true :=
  Or.inl (by decide +kernel)

def cell73 : QuadraticCell :=
  ⟨96, ![0, 10, 13, 65, 65], ![3, 63, 81, 393, 393], 3272493/10^8, 260950730/10^8⟩
theorem cell73_ok : cell73.linearCheck = true ∨ cell73.check = true :=
  Or.inr (by decide +kernel)

def cell74 : QuadraticCell :=
  ⟨96, ![0, 10, 13, 65, 66], ![3, 63, 81, 393, 399], 3272493/10^8, 267302390/10^8⟩
theorem cell74_ok : cell74.linearCheck = true ∨ cell74.check = true :=
  Or.inl (by decide +kernel)

def cell75 : QuadraticCell :=
  ⟨96, ![0, 10, 13, 65, 67], ![3, 63, 81, 393, 405], 3272493/10^8, 273749157/10^8⟩
theorem cell75_ok : cell75.linearCheck = true ∨ cell75.check = true :=
  Or.inl (by decide +kernel)

def cell76 : QuadraticCell :=
  ⟨96, ![0, 10, 14, 42, 42], ![3, 63, 87, 255, 255], 3272493/10^8, 264037282/10^8⟩
theorem cell76_ok : cell76.linearCheck = true ∨ cell76.check = true :=
  Or.inl (by decide +kernel)

def cell77 : QuadraticCell :=
  ⟨96, ![0, 10, 14, 42, 43], ![3, 63, 87, 255, 261], 3272493/10^8, 257735041/10^8⟩
theorem cell77_ok : cell77.linearCheck = true ∨ cell77.check = true :=
  Or.inr (by decide +kernel)

def cell78 : QuadraticCell :=
  ⟨96, ![0, 10, 14, 62, 64], ![3, 63, 87, 375, 387], 3272493/10^8, 231108291/10^8⟩
theorem cell78_ok : cell78.linearCheck = true ∨ cell78.check = true :=
  Or.inr (by decide +kernel)

def cell79 : QuadraticCell :=
  ⟨96, ![0, 10, 14, 66, 66], ![3, 63, 87, 399, 399], 3272493/10^8, 267926256/10^8⟩
theorem cell79_ok : cell79.linearCheck = true ∨ cell79.check = true :=
  Or.inl (by decide +kernel)

def cell80 : QuadraticCell :=
  ⟨96, ![0, 10, 14, 66, 67], ![3, 63, 87, 399, 405], 3272493/10^8, 274366313/10^8⟩
theorem cell80_ok : cell80.linearCheck = true ∨ cell80.check = true :=
  Or.inl (by decide +kernel)

def cell81 : QuadraticCell :=
  ⟨96, ![0, 10, 14, 67, 67], ![3, 63, 87, 405, 405], 3272493/10^8, 280811167/10^8⟩
theorem cell81_ok : cell81.linearCheck = true ∨ cell81.check = true :=
  Or.inl (by decide +kernel)

def cell82 : QuadraticCell :=
  ⟨96, ![0, 10, 15, 42, 42], ![3, 63, 93, 255, 255], 3272493/10^8, 264069878/10^8⟩
theorem cell82_ok : cell82.linearCheck = true ∨ cell82.check = true :=
  Or.inl (by decide +kernel)

def cell83 : QuadraticCell :=
  ⟨96, ![0, 10, 15, 42, 43], ![3, 63, 93, 255, 261], 3272493/10^8, 257725435/10^8⟩
theorem cell83_ok : cell83.linearCheck = true ∨ cell83.check = true :=
  Or.inr (by decide +kernel)

def cell84 : QuadraticCell :=
  ⟨96, ![0, 10, 15, 62, 64], ![3, 63, 93, 375, 387], 3272493/10^8, 225374461/10^8⟩
theorem cell84_ok : cell84.linearCheck = true ∨ cell84.check = true :=
  Or.inl (by decide +kernel)

def cell85 : QuadraticCell :=
  ⟨96, ![0, 10, 15, 62, 65], ![3, 63, 93, 375, 393], 3272493/10^8, 231466830/10^8⟩
theorem cell85_ok : cell85.linearCheck = true ∨ cell85.check = true :=
  Or.inr (by decide +kernel)

def cell86 : QuadraticCell :=
  ⟨96, ![0, 10, 15, 63, 64], ![3, 63, 93, 381, 387], 3272493/10^8, 231108291/10^8⟩
theorem cell86_ok : cell86.linearCheck = true ∨ cell86.check = true :=
  Or.inr (by decide +kernel)

def cell87 : QuadraticCell :=
  ⟨96, ![0, 10, 15, 66, 66], ![3, 63, 93, 399, 399], 3272493/10^8, 262027032/10^8⟩
theorem cell87_ok : cell87.linearCheck = true ∨ cell87.check = true :=
  Or.inl (by decide +kernel)

def cell88 : QuadraticCell :=
  ⟨96, ![0, 10, 15, 66, 67], ![3, 63, 93, 399, 405], 3272493/10^8, 268454532/10^8⟩
theorem cell88_ok : cell88.linearCheck = true ∨ cell88.check = true :=
  Or.inl (by decide +kernel)

def cell89 : QuadraticCell :=
  ⟨96, ![0, 10, 15, 67, 67], ![3, 63, 93, 405, 405], 3272493/10^8, 274887520/10^8⟩
theorem cell89_ok : cell89.linearCheck = true ∨ cell89.check = true :=
  Or.inl (by decide +kernel)

def cell90 : QuadraticCell :=
  ⟨96, ![0, 10, 28, 32, 74], ![3, 63, 171, 195, 447], 3272493/10^8, 258684732/10^8⟩
theorem cell90_ok : cell90.linearCheck = true ∨ cell90.check = true :=
  Or.inr (by decide +kernel)

def cell91 : QuadraticCell :=
  ⟨96, ![0, 10, 28, 32, 75], ![3, 63, 171, 195, 453], 3272493/10^8, 264684004/10^8⟩
theorem cell91_ok : cell91.linearCheck = true ∨ cell91.check = true :=
  Or.inl (by decide +kernel)

def cell92 : QuadraticCell :=
  ⟨96, ![0, 10, 28, 33, 75], ![3, 63, 171, 201, 453], 3272493/10^8, 258140769/10^8⟩
theorem cell92_ok : cell92.linearCheck = true ∨ cell92.check = true :=
  Or.inr (by decide +kernel)

def cell93 : QuadraticCell :=
  ⟨96, ![0, 10, 29, 32, 75], ![3, 63, 177, 195, 453], 3272493/10^8, 258392138/10^8⟩
theorem cell93_ok : cell93.linearCheck = true ∨ cell93.check = true :=
  Or.inr (by decide +kernel)

def cell94 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 30, 74], ![3, 63, 183, 183, 447], 3272493/10^8, 259007936/10^8⟩
theorem cell94_ok : cell94.linearCheck = true ∨ cell94.check = true :=
  Or.inr (by decide +kernel)

def cell95 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 30, 75], ![3, 63, 183, 183, 453], 3272493/10^8, 264990296/10^8⟩
theorem cell95_ok : cell95.linearCheck = true ∨ cell95.check = true :=
  Or.inl (by decide +kernel)

def cell96 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 30, 76], ![3, 63, 183, 183, 459], 3272493/10^8, 271153687/10^8⟩
theorem cell96_ok : cell96.linearCheck = true ∨ cell96.check = true :=
  Or.inl (by decide +kernel)

def cell97 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 30, 77], ![3, 63, 183, 183, 465], 3272493/10^8, 277460546/10^8⟩
theorem cell97_ok : cell97.linearCheck = true ∨ cell97.check = true :=
  Or.inl (by decide +kernel)

def cell98 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 31, 75], ![3, 63, 183, 189, 453], 3272493/10^8, 258522244/10^8⟩
theorem cell98_ok : cell98.linearCheck = true ∨ cell98.check = true :=
  Or.inr (by decide +kernel)

def cell99 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 31, 76], ![3, 63, 183, 189, 459], 3272493/10^8, 264677574/10^8⟩
theorem cell99_ok : cell99.linearCheck = true ∨ cell99.check = true :=
  Or.inl (by decide +kernel)

def cell100 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 31, 77], ![3, 63, 183, 189, 465], 3272493/10^8, 270978487/10^8⟩
theorem cell100_ok : cell100.linearCheck = true ∨ cell100.check = true :=
  Or.inl (by decide +kernel)

def cell101 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 32, 76], ![3, 63, 183, 195, 459], 3272493/10^8, 258155370/10^8⟩
theorem cell101_ok : cell101.linearCheck = true ∨ cell101.check = true :=
  Or.inr (by decide +kernel)

def cell102 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 32, 77], ![3, 63, 183, 195, 465], 3272493/10^8, 264452869/10^8⟩
theorem cell102_ok : cell102.linearCheck = true ∨ cell102.check = true :=
  Or.inl (by decide +kernel)

def cell103 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 32, 78], ![3, 63, 183, 195, 471], 3272493/10^8, 270861098/10^8⟩
theorem cell103_ok : cell103.linearCheck = true ∨ cell103.check = true :=
  Or.inl (by decide +kernel)

def cell104 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 32, 79], ![3, 63, 183, 195, 477], 3272493/10^8, 277345901/10^8⟩
theorem cell104_ok : cell104.linearCheck = true ∨ cell104.check = true :=
  Or.inl (by decide +kernel)

def cell105 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 33, 77], ![3, 63, 183, 201, 465], 3272493/10^8, 257909392/10^8⟩
theorem cell105_ok : cell105.linearCheck = true ∨ cell105.check = true :=
  Or.inr (by decide +kernel)

def cell106 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 33, 78], ![3, 63, 183, 201, 471], 3272493/10^8, 264317369/10^8⟩
theorem cell106_ok : cell106.linearCheck = true ∨ cell106.check = true :=
  Or.inl (by decide +kernel)

def cell107 : QuadraticCell :=
  ⟨96, ![0, 10, 30, 33, 79], ![3, 63, 183, 201, 477], 3272493/10^8, 270802096/10^8⟩
theorem cell107_ok : cell107.linearCheck = true ∨ cell107.check = true :=
  Or.inl (by decide +kernel)

def cell108 : QuadraticCell :=
  ⟨96, ![0, 10, 31, 31, 76], ![3, 63, 189, 189, 459], 3272493/10^8, 258204875/10^8⟩
theorem cell108_ok : cell108.linearCheck = true ∨ cell108.check = true :=
  Or.inr (by decide +kernel)

def cell109 : QuadraticCell :=
  ⟨96, ![0, 10, 31, 31, 77], ![3, 63, 189, 189, 465], 3272493/10^8, 264499470/10^8⟩
theorem cell109_ok : cell109.linearCheck = true ∨ cell109.check = true :=
  Or.inl (by decide +kernel)

def cell110 : QuadraticCell :=
  ⟨96, ![0, 10, 31, 32, 77], ![3, 63, 189, 195, 465], 3272493/10^8, 257975597/10^8⟩
theorem cell110_ok : cell110.linearCheck = true ∨ cell110.check = true :=
  Or.inr (by decide +kernel)

def cell111 : QuadraticCell :=
  ⟨96, ![0, 10, 31, 32, 78], ![3, 63, 189, 195, 471], 3272493/10^8, 264379204/10^8⟩
theorem cell111_ok : cell111.linearCheck = true ∨ cell111.check = true :=
  Or.inl (by decide +kernel)

def cell112 : QuadraticCell :=
  ⟨96, ![0, 10, 31, 32, 79], ![3, 63, 189, 195, 477], 3272493/10^8, 270861098/10^8⟩
theorem cell112_ok : cell112.linearCheck = true ∨ cell112.check = true :=
  Or.inl (by decide +kernel)

def cell113 : QuadraticCell :=
  ⟨96, ![0, 10, 31, 33, 79], ![3, 63, 189, 201, 477], 3272493/10^8, 264317369/10^8⟩
theorem cell113_ok : cell113.linearCheck = true ∨ cell113.check = true :=
  Or.inl (by decide +kernel)

def cell114 : QuadraticCell :=
  ⟨96, ![0, 10, 32, 32, 79], ![3, 63, 195, 195, 477], 3272493/10^8, 264333968/10^8⟩
theorem cell114_ok : cell114.linearCheck = true ∨ cell114.check = true :=
  Or.inl (by decide +kernel)

def cell115 : QuadraticCell :=
  ⟨96, ![0, 10, 32, 33, 74], ![3, 63, 195, 201, 447], 3272493/10^8, 226546694/10^8⟩
theorem cell115_ok : cell115.linearCheck = true ∨ cell115.check = true :=
  Or.inl (by decide +kernel)

def cell116 : QuadraticCell :=
  ⟨96, ![0, 10, 32, 33, 75], ![3, 63, 195, 201, 453], 3272493/10^8, 232489529/10^8⟩
theorem cell116_ok : cell116.linearCheck = true ∨ cell116.check = true :=
  Or.inr (by decide +kernel)

def cell117 : QuadraticCell :=
  ⟨96, ![0, 10, 32, 34, 76], ![3, 63, 195, 207, 459], 3272493/10^8, 232085838/10^8⟩
theorem cell117_ok : cell117.linearCheck = true ∨ cell117.check = true :=
  Or.inr (by decide +kernel)

def cell118 : QuadraticCell :=
  ⟨96, ![0, 10, 32, 35, 76], ![3, 63, 195, 213, 459], 3272493/10^8, 225581581/10^8⟩
theorem cell118_ok : cell118.linearCheck = true ∨ cell118.check = true :=
  Or.inl (by decide +kernel)

def cell119 : QuadraticCell :=
  ⟨96, ![0, 10, 32, 35, 77], ![3, 63, 195, 213, 465], 3272493/10^8, 231875656/10^8⟩
theorem cell119_ok : cell119.linearCheck = true ∨ cell119.check = true :=
  Or.inr (by decide +kernel)

def cell120 : QuadraticCell :=
  ⟨96, ![0, 10, 33, 33, 74], ![3, 63, 201, 201, 447], 3272493/10^8, 220009770/10^8⟩
theorem cell120_ok : cell120.linearCheck = true ∨ cell120.check = true :=
  Or.inl (by decide +kernel)

def cell121 : QuadraticCell :=
  ⟨96, ![0, 10, 33, 33, 75], ![3, 63, 201, 201, 453], 3272493/10^8, 225949445/10^8⟩
theorem cell121_ok : cell121.linearCheck = true ∨ cell121.check = true :=
  Or.inl (by decide +kernel)

def cell122 : QuadraticCell :=
  ⟨96, ![0, 10, 33, 33, 76], ![3, 63, 201, 201, 459], 3272493/10^8, 232081830/10^8⟩
theorem cell122_ok : cell122.linearCheck = true ∨ cell122.check = true :=
  Or.inr (by decide +kernel)

def cell123 : QuadraticCell :=
  ⟨96, ![0, 10, 33, 34, 76], ![3, 63, 201, 207, 459], 3272493/10^8, 225543717/10^8⟩
theorem cell123_ok : cell123.linearCheck = true ∨ cell123.check = true :=
  Or.inl (by decide +kernel)

def cell124 : QuadraticCell :=
  ⟨96, ![0, 10, 33, 34, 77], ![3, 63, 201, 207, 465], 3272493/10^8, 231831054/10^8⟩
theorem cell124_ok : cell124.linearCheck = true ∨ cell124.check = true :=
  Or.inr (by decide +kernel)

def cell125 : QuadraticCell :=
  ⟨96, ![0, 10, 33, 35, 76], ![3, 63, 201, 213, 459], 3272493/10^8, 219039020/10^8⟩
theorem cell125_ok : cell125.linearCheck = true ∨ cell125.check = true :=
  Or.inl (by decide +kernel)

def cell126 : QuadraticCell :=
  ⟨96, ![0, 10, 33, 35, 77], ![3, 63, 201, 213, 465], 3272493/10^8, 225332282/10^8⟩
theorem cell126_ok : cell126.linearCheck = true ∨ cell126.check = true :=
  Or.inl (by decide +kernel)

def cell127 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 42, 42], ![3, 69, 69, 255, 255], 3272493/10^8, 263596156/10^8⟩
theorem cell127_ok : cell127.linearCheck = true ∨ cell127.check = true :=
  Or.inl (by decide +kernel)

def cell128 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 42, 43], ![3, 69, 69, 255, 261], 3272493/10^8, 257390674/10^8⟩
theorem cell128_ok : cell128.linearCheck = true ∨ cell128.check = true :=
  Or.inr (by decide +kernel)

def cell129 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 42, 47], ![3, 69, 69, 255, 285], 3272493/10^8, 234687134/10^8⟩
theorem cell129_ok : cell129.linearCheck = true ∨ cell129.check = true :=
  Or.inr (by decide +kernel)

def cell130 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 43, 46], ![3, 69, 69, 261, 279], 3272493/10^8, 233857475/10^8⟩
theorem cell130_ok : cell130.linearCheck = true ∨ cell130.check = true :=
  Or.inr (by decide +kernel)

def cell131 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 43, 47], ![3, 69, 69, 261, 285], 3272493/10^8, 228621548/10^8⟩
theorem cell131_ok : cell131.linearCheck = true ∨ cell131.check = true :=
  Or.inr (by decide +kernel)

def cell132 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 44, 45], ![3, 69, 69, 267, 273], 3272493/10^8, 233445348/10^8⟩
theorem cell132_ok : cell132.linearCheck = true ∨ cell132.check = true :=
  Or.inr (by decide +kernel)

def cell133 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 45, 45], ![3, 69, 69, 273, 273], 3272493/10^8, 227726564/10^8⟩
theorem cell133_ok : cell133.linearCheck = true ∨ cell133.check = true :=
  Or.inl (by decide +kernel)

def cell134 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 60, 62], ![3, 69, 69, 363, 375], 3272493/10^8, 219776732/10^8⟩
theorem cell134_ok : cell134.linearCheck = true ∨ cell134.check = true :=
  Or.inl (by decide +kernel)

def cell135 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 60, 63], ![3, 69, 69, 363, 381], 3272493/10^8, 225466227/10^8⟩
theorem cell135_ok : cell135.linearCheck = true ∨ cell135.check = true :=
  Or.inl (by decide +kernel)

def cell136 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 61, 62], ![3, 69, 69, 369, 375], 3272493/10^8, 225001901/10^8⟩
theorem cell136_ok : cell136.linearCheck = true ∨ cell136.check = true :=
  Or.inl (by decide +kernel)

def cell137 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 61, 63], ![3, 69, 69, 369, 381], 3272493/10^8, 230746557/10^8⟩
theorem cell137_ok : cell137.linearCheck = true ∨ cell137.check = true :=
  Or.inr (by decide +kernel)

def cell138 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 62, 62], ![3, 69, 69, 375, 375], 3272493/10^8, 230532122/10^8⟩
theorem cell138_ok : cell138.linearCheck = true ∨ cell138.check = true :=
  Or.inr (by decide +kernel)

def cell139 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 64, 65], ![3, 69, 69, 387, 393], 3272493/10^8, 260488752/10^8⟩
theorem cell139_ok : cell139.linearCheck = true ∨ cell139.check = true :=
  Or.inr (by decide +kernel)

def cell140 : QuadraticCell :=
  ⟨96, ![0, 11, 11, 65, 65], ![3, 69, 69, 393, 393], 3272493/10^8, 266734429/10^8⟩
theorem cell140_ok : cell140.linearCheck = true ∨ cell140.check = true :=
  Or.inl (by decide +kernel)

def cell141 : QuadraticCell :=
  ⟨96, ![0, 11, 12, 42, 42], ![3, 69, 75, 255, 255], 3272493/10^8, 264583117/10^8⟩
theorem cell141_ok : cell141.linearCheck = true ∨ cell141.check = true :=
  Or.inl (by decide +kernel)

def cell142 : QuadraticCell :=
  ⟨96, ![0, 11, 12, 42, 43], ![3, 69, 75, 255, 261], 3272493/10^8, 258328034/10^8⟩
theorem cell142_ok : cell142.linearCheck = true ∨ cell142.check = true :=
  Or.inr (by decide +kernel)

def cell143 : QuadraticCell :=
  ⟨96, ![0, 11, 12, 44, 45], ![3, 69, 75, 267, 273], 3272493/10^8, 234113309/10^8⟩
theorem cell143_ok : cell143.linearCheck = true ∨ cell143.check = true :=
  Or.inr (by decide +kernel)

def cell144 : QuadraticCell :=
  ⟨96, ![0, 11, 12, 45, 45], ![3, 69, 75, 273, 273], 3272493/10^8, 228307070/10^8⟩
theorem cell144_ok : cell144.linearCheck = true ∨ cell144.check = true :=
  Or.inl (by decide +kernel)

def cell145 : QuadraticCell :=
  ⟨96, ![0, 11, 12, 62, 62], ![3, 69, 75, 375, 375], 3272493/10^8, 225512214/10^8⟩
theorem cell145_ok : cell145.linearCheck = true ∨ cell145.check = true :=
  Or.inl (by decide +kernel)

def cell146 : QuadraticCell :=
  ⟨96, ![0, 11, 12, 62, 63], ![3, 69, 75, 375, 381], 3272493/10^8, 231247354/10^8⟩
theorem cell146_ok : cell146.linearCheck = true ∨ cell146.check = true :=
  Or.inr (by decide +kernel)

def cell147 : QuadraticCell :=
  ⟨96, ![0, 11, 12, 64, 66], ![3, 69, 75, 387, 399], 3272493/10^8, 261581073/10^8⟩
theorem cell147_ok : cell147.linearCheck = true ∨ cell147.check = true :=
  Or.inl (by decide +kernel)

def cell148 : QuadraticCell :=
  ⟨96, ![0, 11, 12, 64, 67], ![3, 69, 75, 387, 405], 3272493/10^8, 268016297/10^8⟩
theorem cell148_ok : cell148.linearCheck = true ∨ cell148.check = true :=
  Or.inl (by decide +kernel)

def cell149 : QuadraticCell :=
  ⟨96, ![0, 11, 12, 65, 65], ![3, 69, 75, 393, 393], 3272493/10^8, 261461879/10^8⟩
theorem cell149_ok : cell149.linearCheck = true ∨ cell149.check = true :=
  Or.inl (by decide +kernel)

def cell150 : QuadraticCell :=
  ⟨96, ![0, 11, 12, 65, 66], ![3, 69, 75, 393, 399], 3272493/10^8, 267809420/10^8⟩
theorem cell150_ok : cell150.linearCheck = true ∨ cell150.check = true :=
  Or.inl (by decide +kernel)

def cell151 : QuadraticCell :=
  ⟨96, ![0, 11, 12, 65, 67], ![3, 69, 75, 393, 405], 3272493/10^8, 274253301/10^8⟩
theorem cell151_ok : cell151.linearCheck = true ∨ cell151.check = true :=
  Or.inl (by decide +kernel)

def cell152 : QuadraticCell :=
  ⟨96, ![0, 11, 13, 42, 42], ![3, 69, 81, 255, 255], 3272493/10^8, 265304549/10^8⟩
theorem cell152_ok : cell152.linearCheck = true ∨ cell152.check = true :=
  Or.inl (by decide +kernel)

def cell153 : QuadraticCell :=
  ⟨96, ![0, 11, 13, 42, 43], ![3, 69, 81, 255, 261], 3272493/10^8, 259003623/10^8⟩
theorem cell153_ok : cell153.linearCheck = true ∨ cell153.check = true :=
  Or.inr (by decide +kernel)

def cell154 : QuadraticCell :=
  ⟨96, ![0, 11, 13, 44, 45], ![3, 69, 81, 267, 273], 3272493/10^8, 234536119/10^8⟩
theorem cell154_ok : cell154.linearCheck = true ∨ cell154.check = true :=
  Or.inr (by decide +kernel)

def cell155 : QuadraticCell :=
  ⟨96, ![0, 11, 13, 45, 45], ![3, 69, 81, 273, 273], 3272493/10^8, 228646991/10^8⟩
theorem cell155_ok : cell155.linearCheck = true ∨ cell155.check = true :=
  Or.inr (by decide +kernel)

def cell156 : QuadraticCell :=
  ⟨96, ![0, 11, 13, 62, 62], ![3, 69, 81, 375, 375], 3272493/10^8, 220299149/10^8⟩
theorem cell156_ok : cell156.linearCheck = true ∨ cell156.check = true :=
  Or.inl (by decide +kernel)

def cell157 : QuadraticCell :=
  ⟨96, ![0, 11, 13, 62, 63], ![3, 69, 81, 375, 381], 3272493/10^8, 225978727/10^8⟩
theorem cell157_ok : cell157.linearCheck = true ∨ cell157.check = true :=
  Or.inl (by decide +kernel)

def cell158 : QuadraticCell :=
  ⟨96, ![0, 11, 13, 62, 64], ![3, 69, 81, 375, 387], 3272493/10^8, 231896606/10^8⟩
theorem cell158_ok : cell158.linearCheck = true ∨ cell158.check = true :=
  Or.inr (by decide +kernel)

def cell159 : QuadraticCell :=
  ⟨96, ![0, 11, 13, 63, 63], ![3, 69, 81, 381, 381], 3272493/10^8, 231703901/10^8⟩
theorem cell159_ok : cell159.linearCheck = true ∨ cell159.check = true :=
  Or.inr (by decide +kernel)

def cell160 : QuadraticCell :=
  ⟨96, ![0, 11, 13, 64, 67], ![3, 69, 81, 387, 405], 3272493/10^8, 262541291/10^8⟩
theorem cell160_ok : cell160.linearCheck = true ∨ cell160.check = true :=
  Or.inl (by decide +kernel)

def cell161 : QuadraticCell :=
  ⟨96, ![0, 11, 13, 65, 66], ![3, 69, 81, 393, 399], 3272493/10^8, 262323233/10^8⟩
theorem cell161_ok : cell161.linearCheck = true ∨ cell161.check = true :=
  Or.inl (by decide +kernel)

def cell162 : QuadraticCell :=
  ⟨96, ![0, 11, 13, 65, 67], ![3, 69, 81, 393, 405], 3272493/10^8, 268751451/10^8⟩
theorem cell162_ok : cell162.linearCheck = true ∨ cell162.check = true :=
  Or.inl (by decide +kernel)

def cell163 : QuadraticCell :=
  ⟨96, ![0, 11, 14, 42, 42], ![3, 69, 87, 255, 255], 3272493/10^8, 265759533/10^8⟩
theorem cell163_ok : cell163.linearCheck = true ∨ cell163.check = true :=
  Or.inl (by decide +kernel)

def cell164 : QuadraticCell :=
  ⟨96, ![0, 11, 14, 42, 43], ![3, 69, 87, 255, 261], 3272493/10^8, 259416602/10^8⟩
theorem cell164_ok : cell164.linearCheck = true ∨ cell164.check = true :=
  Or.inr (by decide +kernel)

def cell165 : QuadraticCell :=
  ⟨96, ![0, 11, 14, 62, 64], ![3, 69, 87, 375, 387], 3272493/10^8, 226399718/10^8⟩
theorem cell165_ok : cell165.linearCheck = true ∨ cell165.check = true :=
  Or.inl (by decide +kernel)

def cell166 : QuadraticCell :=
  ⟨96, ![0, 11, 14, 62, 65], ![3, 69, 87, 375, 393], 3272493/10^8, 232477665/10^8⟩
theorem cell166_ok : cell166.linearCheck = true ∨ cell166.check = true :=
  Or.inr (by decide +kernel)

def cell167 : QuadraticCell :=
  ⟨96, ![0, 11, 14, 63, 64], ![3, 69, 87, 381, 387], 3272493/10^8, 232114508/10^8⟩
theorem cell167_ok : cell167.linearCheck = true ∨ cell167.check = true :=
  Or.inr (by decide +kernel)

def cell168 : QuadraticCell :=
  ⟨96, ![0, 11, 14, 66, 66], ![3, 69, 87, 399, 399], 3272493/10^8, 262972576/10^8⟩
theorem cell168_ok : cell168.linearCheck = true ∨ cell168.check = true :=
  Or.inl (by decide +kernel)

def cell169 : QuadraticCell :=
  ⟨96, ![0, 11, 14, 66, 67], ![3, 69, 87, 399, 405], 3272493/10^8, 269393396/10^8⟩
theorem cell169_ok : cell169.linearCheck = true ∨ cell169.check = true :=
  Or.inl (by decide +kernel)

def cell170 : QuadraticCell :=
  ⟨96, ![0, 11, 14, 67, 67], ![3, 69, 87, 405, 405], 3272493/10^8, 275819997/10^8⟩
theorem cell170_ok : cell170.linearCheck = true ∨ cell170.check = true :=
  Or.inl (by decide +kernel)

def cell171 : QuadraticCell :=
  ⟨96, ![0, 11, 15, 42, 42], ![3, 69, 93, 255, 255], 3272493/10^8, 265947492/10^8⟩
theorem cell171_ok : cell171.linearCheck = true ∨ cell171.check = true :=
  Or.inl (by decide +kernel)

def cell172 : QuadraticCell :=
  ⟨96, ![0, 11, 15, 42, 43], ![3, 69, 93, 255, 261], 3272493/10^8, 259566458/10^8⟩
theorem cell172_ok : cell172.linearCheck = true ∨ cell172.check = true :=
  Or.inr (by decide +kernel)

def cell173 : QuadraticCell :=
  ⟨96, ![0, 11, 15, 62, 64], ![3, 69, 93, 375, 387], 3272493/10^8, 220730973/10^8⟩
theorem cell173_ok : cell173.linearCheck = true ∨ cell173.check = true :=
  Or.inl (by decide +kernel)

def cell174 : QuadraticCell :=
  ⟨96, ![0, 11, 15, 62, 65], ![3, 69, 93, 375, 393], 3272493/10^8, 226773641/10^8⟩
theorem cell174_ok : cell174.linearCheck = true ∨ cell174.check = true :=
  Or.inl (by decide +kernel)

def cell175 : QuadraticCell :=
  ⟨96, ![0, 11, 15, 63, 64], ![3, 69, 93, 381, 387], 3272493/10^8, 226399718/10^8⟩
theorem cell175_ok : cell175.linearCheck = true ∨ cell175.check = true :=
  Or.inl (by decide +kernel)

def cell176 : QuadraticCell :=
  ⟨96, ![0, 11, 15, 63, 65], ![3, 69, 93, 381, 393], 3272493/10^8, 232477665/10^8⟩
theorem cell176_ok : cell176.linearCheck = true ∨ cell176.check = true :=
  Or.inr (by decide +kernel)

def cell177 : QuadraticCell :=
  ⟨96, ![0, 11, 15, 64, 64], ![3, 69, 93, 387, 387], 3272493/10^8, 232308450/10^8⟩
theorem cell177_ok : cell177.linearCheck = true ∨ cell177.check = true :=
  Or.inr (by decide +kernel)

def cell178 : QuadraticCell :=
  ⟨96, ![0, 11, 15, 66, 67], ![3, 69, 93, 399, 405], 3272493/10^8, 263527017/10^8⟩
theorem cell178_ok : cell178.linearCheck = true ∨ cell178.check = true :=
  Or.inl (by decide +kernel)

def cell179 : QuadraticCell :=
  ⟨96, ![0, 11, 15, 67, 67], ![3, 69, 93, 405, 405], 3272493/10^8, 269940054/10^8⟩
theorem cell179_ok : cell179.linearCheck = true ∨ cell179.check = true :=
  Or.inl (by decide +kernel)

def cell180 : QuadraticCell :=
  ⟨96, ![0, 11, 28, 32, 74], ![3, 69, 171, 195, 447], 3272493/10^8, 258063123/10^8⟩
theorem cell180_ok : cell180.linearCheck = true ∨ cell180.check = true :=
  Or.inr (by decide +kernel)

def cell181 : QuadraticCell :=
  ⟨96, ![0, 11, 28, 32, 75], ![3, 69, 171, 195, 453], 3272493/10^8, 263995427/10^8⟩
theorem cell181_ok : cell181.linearCheck = true ∨ cell181.check = true :=
  Or.inl (by decide +kernel)

def cell182 : QuadraticCell :=
  ⟨96, ![0, 11, 29, 32, 75], ![3, 69, 177, 195, 453], 3272493/10^8, 257750334/10^8⟩
theorem cell182_ok : cell182.linearCheck = true ∨ cell182.check = true :=
  Or.inr (by decide +kernel)

def cell183 : QuadraticCell :=
  ⟨96, ![0, 11, 30, 30, 74], ![3, 69, 183, 183, 447], 3272493/10^8, 258428568/10^8⟩
theorem cell183_ok : cell183.linearCheck = true ∨ cell183.check = true :=
  Or.inr (by decide +kernel)

def cell184 : QuadraticCell :=
  ⟨96, ![0, 11, 30, 30, 75], ![3, 69, 183, 183, 453], 3272493/10^8, 264343053/10^8⟩
theorem cell184_ok : cell184.linearCheck = true ∨ cell184.check = true :=
  Or.inl (by decide +kernel)

def cell185 : QuadraticCell :=
  ⟨96, ![0, 11, 30, 30, 76], ![3, 69, 183, 183, 459], 3272493/10^8, 270451170/10^8⟩
theorem cell185_ok : cell185.linearCheck = true ∨ cell185.check = true :=
  Or.inl (by decide +kernel)

def cell186 : QuadraticCell :=
  ⟨96, ![0, 11, 30, 30, 77], ![3, 69, 183, 183, 465], 3272493/10^8, 276714824/10^8⟩
theorem cell186_ok : cell186.linearCheck = true ∨ cell186.check = true :=
  Or.inl (by decide +kernel)

def cell187 : QuadraticCell :=
  ⟨96, ![0, 11, 30, 31, 75], ![3, 69, 183, 189, 453], 3272493/10^8, 257901744/10^8⟩
theorem cell187_ok : cell187.linearCheck = true ∨ cell187.check = true :=
  Or.inr (by decide +kernel)

def cell188 : QuadraticCell :=
  ⟨96, ![0, 11, 30, 31, 76], ![3, 69, 183, 189, 459], 3272493/10^8, 263999806/10^8⟩
theorem cell188_ok : cell188.linearCheck = true ∨ cell188.check = true :=
  Or.inl (by decide +kernel)

def cell189 : QuadraticCell :=
  ⟨96, ![0, 11, 30, 31, 77], ![3, 69, 183, 189, 465], 3272493/10^8, 270255890/10^8⟩
theorem cell189_ok : cell189.linearCheck = true ∨ cell189.check = true :=
  Or.inl (by decide +kernel)

def cell190 : QuadraticCell :=
  ⟨96, ![0, 11, 30, 32, 77], ![3, 69, 183, 195, 465], 3272493/10^8, 263744068/10^8⟩
theorem cell190_ok : cell190.linearCheck = true ∨ cell190.check = true :=
  Or.inl (by decide +kernel)

def cell191 : QuadraticCell :=
  ⟨96, ![0, 11, 30, 32, 78], ![3, 69, 183, 195, 471], 3272493/10^8, 270118157/10^8⟩
theorem cell191_ok : cell191.linearCheck = true ∨ cell191.check = true :=
  Or.inl (by decide +kernel)

def cell192 : QuadraticCell :=
  ⟨96, ![0, 11, 30, 32, 79], ![3, 69, 183, 195, 477], 3272493/10^8, 276580308/10^8⟩
theorem cell192_ok : cell192.linearCheck = true ∨ cell192.check = true :=
  Or.inl (by decide +kernel)

def cell193 : QuadraticCell :=
  ⟨96, ![0, 11, 30, 33, 78], ![3, 69, 183, 201, 471], 3272493/10^8, 263577189/10^8⟩
theorem cell193_ok : cell193.linearCheck = true ∨ cell193.check = true :=
  Or.inl (by decide +kernel)

def cell194 : QuadraticCell :=
  ⟨96, ![0, 11, 30, 33, 79], ![3, 69, 183, 201, 477], 3272493/10^8, 270038649/10^8⟩
theorem cell194_ok : cell194.linearCheck = true ∨ cell194.check = true :=
  Or.inl (by decide +kernel)

def cell195 : QuadraticCell :=
  ⟨96, ![0, 11, 31, 31, 77], ![3, 69, 189, 189, 465], 3272493/10^8, 263801139/10^8⟩
theorem cell195_ok : cell195.linearCheck = true ∨ cell195.check = true :=
  Or.inl (by decide +kernel)

def cell196 : QuadraticCell :=
  ⟨96, ![0, 11, 31, 32, 78], ![3, 69, 189, 195, 471], 3272493/10^8, 263660035/10^8⟩
theorem cell196_ok : cell196.linearCheck = true ∨ cell196.check = true :=
  Or.inl (by decide +kernel)

def cell197 : QuadraticCell :=
  ⟨96, ![0, 11, 31, 32, 79], ![3, 69, 189, 195, 477], 3272493/10^8, 270118157/10^8⟩
theorem cell197_ok : cell197.linearCheck = true ∨ cell197.check = true :=
  Or.inl (by decide +kernel)

def cell198 : QuadraticCell :=
  ⟨96, ![0, 11, 31, 33, 74], ![3, 69, 189, 201, 447], 3272493/10^8, 232562841/10^8⟩
theorem cell198_ok : cell198.linearCheck = true ∨ cell198.check = true :=
  Or.inr (by decide +kernel)

def cell199 : QuadraticCell :=
  ⟨96, ![0, 11, 31, 33, 79], ![3, 69, 189, 201, 477], 3272493/10^8, 263577189/10^8⟩
theorem cell199_ok : cell199.linearCheck = true ∨ cell199.check = true :=
  Or.inl (by decide +kernel)

def cell200 : QuadraticCell :=
  ⟨96, ![0, 11, 32, 32, 74], ![3, 69, 195, 195, 447], 3272493/10^8, 232607213/10^8⟩
theorem cell200_ok : cell200.linearCheck = true ∨ cell200.check = true :=
  Or.inr (by decide +kernel)

def cell201 : QuadraticCell :=
  ⟨96, ![0, 11, 32, 32, 79], ![3, 69, 195, 195, 477], 3272493/10^8, 263604323/10^8⟩
theorem cell201_ok : cell201.linearCheck = true ∨ cell201.check = true :=
  Or.inl (by decide +kernel)

def cell202 : QuadraticCell :=
  ⟨96, ![0, 11, 32, 33, 74], ![3, 69, 195, 201, 447], 3272493/10^8, 226080838/10^8⟩
theorem cell202_ok : cell202.linearCheck = true ∨ cell202.check = true :=
  Or.inl (by decide +kernel)

def cell203 : QuadraticCell :=
  ⟨96, ![0, 11, 32, 33, 75], ![3, 69, 195, 201, 453], 3272493/10^8, 231943313/10^8⟩
theorem cell203_ok : cell203.linearCheck = true ∨ cell203.check = true :=
  Or.inr (by decide +kernel)

def cell204 : QuadraticCell :=
  ⟨96, ![0, 11, 32, 34, 76], ![3, 69, 195, 207, 459], 3272493/10^8, 231468957/10^8⟩
theorem cell204_ok : cell204.linearCheck = true ∨ cell204.check = true :=
  Or.inr (by decide +kernel)

def cell205 : QuadraticCell :=
  ⟨96, ![0, 11, 32, 35, 76], ![3, 69, 195, 213, 459], 3272493/10^8, 224946863/10^8⟩
theorem cell205_ok : cell205.linearCheck = true ∨ cell205.check = true :=
  Or.inl (by decide +kernel)

def cell206 : QuadraticCell :=
  ⟨96, ![0, 11, 32, 35, 77], ![3, 69, 195, 213, 465], 3272493/10^8, 231187343/10^8⟩
theorem cell206_ok : cell206.linearCheck = true ∨ cell206.check = true :=
  Or.inr (by decide +kernel)

def cell207 : QuadraticCell :=
  ⟨96, ![0, 11, 33, 33, 74], ![3, 69, 201, 201, 447], 3272493/10^8, 219555502/10^8⟩
theorem cell207_ok : cell207.linearCheck = true ∨ cell207.check = true :=
  Or.inl (by decide +kernel)

def cell208 : QuadraticCell :=
  ⟨96, ![0, 11, 33, 33, 75], ![3, 69, 201, 201, 453], 3272493/10^8, 225412177/10^8⟩
theorem cell208_ok : cell208.linearCheck = true ∨ cell208.check = true :=
  Or.inl (by decide +kernel)

def cell209 : QuadraticCell :=
  ⟨96, ![0, 11, 33, 33, 76], ![3, 69, 201, 201, 459], 3272493/10^8, 231476986/10^8⟩
theorem cell209_ok : cell209.linearCheck = true ∨ cell209.check = true :=
  Or.inr (by decide +kernel)

def cell210 : QuadraticCell :=
  ⟨96, ![0, 11, 33, 34, 76], ![3, 69, 201, 207, 459], 3272493/10^8, 224933743/10^8⟩
theorem cell210_ok : cell210.linearCheck = true ∨ cell210.check = true :=
  Or.inl (by decide +kernel)

def cell211 : QuadraticCell :=
  ⟨96, ![0, 11, 33, 34, 77], ![3, 69, 201, 207, 465], 3272493/10^8, 231166788/10^8⟩
theorem cell211_ok : cell211.linearCheck = true ∨ cell211.check = true :=
  Or.inr (by decide +kernel)

def cell212 : QuadraticCell :=
  ⟨96, ![0, 11, 33, 35, 76], ![3, 69, 201, 213, 459], 3272493/10^8, 218410880/10^8⟩
theorem cell212_ok : cell212.linearCheck = true ∨ cell212.check = true :=
  Or.inl (by decide +kernel)

def cell213 : QuadraticCell :=
  ⟨96, ![0, 11, 33, 35, 77], ![3, 69, 201, 213, 465], 3272493/10^8, 224648801/10^8⟩
theorem cell213_ok : cell213.linearCheck = true ∨ cell213.check = true :=
  Or.inl (by decide +kernel)

def cell214 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 40, 44], ![3, 75, 75, 243, 267], 3272493/10^8, 266135342/10^8⟩
theorem cell214_ok : cell214.linearCheck = true ∨ cell214.check = true :=
  Or.inl (by decide +kernel)

def cell215 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 40, 45], ![3, 75, 75, 243, 273], 3272493/10^8, 260139926/10^8⟩
theorem cell215_ok : cell215.linearCheck = true ∨ cell215.check = true :=
  Or.inr (by decide +kernel)

def cell216 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 41, 44], ![3, 75, 75, 249, 267], 3272493/10^8, 259662463/10^8⟩
theorem cell216_ok : cell216.linearCheck = true ∨ cell216.check = true :=
  Or.inr (by decide +kernel)

def cell217 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 42, 42], ![3, 75, 75, 255, 255], 3272493/10^8, 265727609/10^8⟩
theorem cell217_ok : cell217.linearCheck = true ∨ cell217.check = true :=
  Or.inl (by decide +kernel)

def cell218 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 42, 43], ![3, 75, 75, 255, 261], 3272493/10^8, 259427119/10^8⟩
theorem cell218_ok : cell218.linearCheck = true ∨ cell218.check = true :=
  Or.inr (by decide +kernel)

def cell219 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 44, 45], ![3, 75, 75, 267, 273], 3272493/10^8, 234961690/10^8⟩
theorem cell219_ok : cell219.linearCheck = true ∨ cell219.check = true :=
  Or.inr (by decide +kernel)

def cell220 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 44, 46], ![3, 75, 75, 267, 279], 3272493/10^8, 229275046/10^8⟩
theorem cell220_ok : cell220.linearCheck = true ∨ cell220.check = true :=
  Or.inr (by decide +kernel)

def cell221 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 44, 47], ![3, 75, 75, 267, 285], 3272493/10^8, 223867374/10^8⟩
theorem cell221_ok : cell221.linearCheck = true ∨ cell221.check = true :=
  Or.inl (by decide +kernel)

def cell222 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 45, 45], ![3, 75, 75, 273, 273], 3272493/10^8, 229073114/10^8⟩
theorem cell222_ok : cell222.linearCheck = true ∨ cell222.check = true :=
  Or.inr (by decide +kernel)

def cell223 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 45, 46], ![3, 75, 75, 273, 279], 3272493/10^8, 223427847/10^8⟩
theorem cell223_ok : cell223.linearCheck = true ∨ cell223.check = true :=
  Or.inl (by decide +kernel)

def cell224 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 45, 47], ![3, 75, 75, 273, 285], 3272493/10^8, 218069869/10^8⟩
theorem cell224_ok : cell224.linearCheck = true ∨ cell224.check = true :=
  Or.inl (by decide +kernel)

def cell225 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 62, 62], ![3, 75, 75, 375, 375], 3272493/10^8, 220572213/10^8⟩
theorem cell225_ok : cell225.linearCheck = true ∨ cell225.check = true :=
  Or.inl (by decide +kernel)

def cell226 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 62, 63], ![3, 75, 75, 375, 381], 3272493/10^8, 226246953/10^8⟩
theorem cell226_ok : cell226.linearCheck = true ∨ cell226.check = true :=
  Or.inl (by decide +kernel)

def cell227 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 62, 64], ![3, 75, 75, 375, 387], 3272493/10^8, 232160736/10^8⟩
theorem cell227_ok : cell227.linearCheck = true ∨ cell227.check = true :=
  Or.inr (by decide +kernel)

def cell228 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 63, 63], ![3, 75, 75, 381, 381], 3272493/10^8, 231967475/10^8⟩
theorem cell228_ok : cell228.linearCheck = true ∨ cell228.check = true :=
  Or.inr (by decide +kernel)

def cell229 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 64, 67], ![3, 75, 75, 387, 405], 3272493/10^8, 262790031/10^8⟩
theorem cell229_ok : cell229.linearCheck = true ∨ cell229.check = true :=
  Or.inl (by decide +kernel)

def cell230 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 65, 66], ![3, 75, 75, 393, 399], 3272493/10^8, 262570873/10^8⟩
theorem cell230_ok : cell230.linearCheck = true ∨ cell230.check = true :=
  Or.inl (by decide +kernel)

def cell231 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 65, 67], ![3, 75, 75, 393, 405], 3272493/10^8, 268997473/10^8⟩
theorem cell231_ok : cell231.linearCheck = true ∨ cell231.check = true :=
  Or.inl (by decide +kernel)

def cell232 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 66, 66], ![3, 75, 75, 399, 399], 3272493/10^8, 268904357/10^8⟩
theorem cell232_ok : cell232.linearCheck = true ∨ cell232.check = true :=
  Or.inl (by decide +kernel)

def cell233 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 66, 67], ![3, 75, 75, 399, 405], 3272493/10^8, 275338319/10^8⟩
theorem cell233_ok : cell233.linearCheck = true ∨ cell233.check = true :=
  Or.inl (by decide +kernel)

def cell234 : QuadraticCell :=
  ⟨96, ![0, 12, 12, 67, 67], ![3, 75, 75, 405, 405], 3272493/10^8, 281777341/10^8⟩
theorem cell234_ok : cell234.linearCheck = true ∨ cell234.check = true :=
  Or.inl (by decide +kernel)

def cell235 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 40, 44], ![3, 75, 81, 243, 267], 3272493/10^8, 266973406/10^8⟩
theorem cell235_ok : cell235.linearCheck = true ∨ cell235.check = true :=
  Or.inl (by decide +kernel)

def cell236 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 40, 45], ![3, 75, 81, 243, 273], 3272493/10^8, 260915195/10^8⟩
theorem cell236_ok : cell236.linearCheck = true ∨ cell236.check = true :=
  Or.inr (by decide +kernel)

def cell237 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 41, 44], ![3, 75, 81, 249, 267], 3272493/10^8, 260478805/10^8⟩
theorem cell237_ok : cell237.linearCheck = true ∨ cell237.check = true :=
  Or.inr (by decide +kernel)

def cell238 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 42, 42], ![3, 75, 81, 255, 255], 3272493/10^8, 266606263/10^8⟩
theorem cell238_ok : cell238.linearCheck = true ∨ cell238.check = true :=
  Or.inl (by decide +kernel)

def cell239 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 42, 43], ![3, 75, 81, 255, 261], 3272493/10^8, 260264084/10^8⟩
theorem cell239_ok : cell239.linearCheck = true ∨ cell239.check = true :=
  Or.inr (by decide +kernel)

def cell240 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 44, 46], ![3, 75, 81, 267, 279], 3272493/10^8, 229789198/10^8⟩
theorem cell240_ok : cell240.linearCheck = true ∨ cell240.check = true :=
  Or.inr (by decide +kernel)

def cell241 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 44, 47], ![3, 75, 81, 267, 285], 3272493/10^8, 224277716/10^8⟩
theorem cell241_ok : cell241.linearCheck = true ∨ cell241.check = true :=
  Or.inl (by decide +kernel)

def cell242 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 45, 45], ![3, 75, 81, 273, 273], 3272493/10^8, 229598083/10^8⟩
theorem cell242_ok : cell242.linearCheck = true ∨ cell242.check = true :=
  Or.inr (by decide +kernel)

def cell243 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 45, 46], ![3, 75, 81, 273, 279], 3272493/10^8, 223859800/10^8⟩
theorem cell243_ok : cell243.linearCheck = true ∨ cell243.check = true :=
  Or.inl (by decide +kernel)

def cell244 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 45, 47], ![3, 75, 81, 273, 285], 3272493/10^8, 218393083/10^8⟩
theorem cell244_ok : cell244.linearCheck = true ∨ cell244.check = true :=
  Or.inl (by decide +kernel)

def cell245 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 62, 62], ![3, 75, 81, 375, 375], 3272493/10^8, 215437966/10^8⟩
theorem cell245_ok : cell245.linearCheck = true ∨ cell245.check = true :=
  Or.inl (by decide +kernel)

def cell246 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 62, 63], ![3, 75, 81, 375, 381], 3272493/10^8, 221052459/10^8⟩
theorem cell246_ok : cell246.linearCheck = true ∨ cell246.check = true :=
  Or.inl (by decide +kernel)

def cell247 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 62, 64], ![3, 75, 81, 375, 387], 3272493/10^8, 226916539/10^8⟩
theorem cell247_ok : cell247.linearCheck = true ∨ cell247.check = true :=
  Or.inl (by decide +kernel)

def cell248 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 63, 63], ![3, 75, 81, 381, 381], 3272493/10^8, 226716795/10^8⟩
theorem cell248_ok : cell248.linearCheck = true ∨ cell248.check = true :=
  Or.inl (by decide +kernel)

def cell249 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 63, 64], ![3, 75, 81, 381, 387], 3272493/10^8, 232621777/10^8⟩
theorem cell249_ok : cell249.linearCheck = true ∨ cell249.check = true :=
  Or.inr (by decide +kernel)

def cell250 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 65, 67], ![3, 75, 81, 393, 405], 3272493/10^8, 263548040/10^8⟩
theorem cell250_ok : cell250.linearCheck = true ∨ cell250.check = true :=
  Or.inl (by decide +kernel)

def cell251 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 66, 66], ![3, 75, 81, 399, 399], 3272493/10^8, 263449252/10^8⟩
theorem cell251_ok : cell251.linearCheck = true ∨ cell251.check = true :=
  Or.inl (by decide +kernel)

def cell252 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 66, 67], ![3, 75, 81, 399, 405], 3272493/10^8, 269866673/10^8⟩
theorem cell252_ok : cell252.linearCheck = true ∨ cell252.check = true :=
  Or.inl (by decide +kernel)

def cell253 : QuadraticCell :=
  ⟨96, ![0, 12, 13, 67, 67], ![3, 75, 81, 405, 405], 3272493/10^8, 276290024/10^8⟩
theorem cell253_ok : cell253.linearCheck = true ∨ cell253.check = true :=
  Or.inl (by decide +kernel)

def cell254 : QuadraticCell :=
  ⟨96, ![0, 12, 14, 44, 46], ![3, 75, 87, 267, 279], 3272493/10^8, 230061524/10^8⟩
theorem cell254_ok : cell254.linearCheck = true ∨ cell254.check = true :=
  Or.inr (by decide +kernel)

def cell255 : QuadraticCell :=
  ⟨96, ![0, 12, 14, 44, 47], ![3, 75, 87, 267, 285], 3272493/10^8, 224450757/10^8⟩
theorem cell255_ok : cell255.linearCheck = true ∨ cell255.check = true :=
  Or.inl (by decide +kernel)

def cell256 : QuadraticCell :=
  ⟨96, ![0, 12, 14, 45, 45], ![3, 75, 87, 273, 273], 3272493/10^8, 229881386/10^8⟩
theorem cell256_ok : cell256.linearCheck = true ∨ cell256.check = true :=
  Or.inr (by decide +kernel)

def cell257 : QuadraticCell :=
  ⟨96, ![0, 12, 14, 45, 46], ![3, 75, 87, 273, 279], 3272493/10^8, 224054815/10^8⟩
theorem cell257_ok : cell257.linearCheck = true ∨ cell257.check = true :=
  Or.inl (by decide +kernel)

def cell258 : QuadraticCell :=
  ⟨96, ![0, 12, 14, 45, 47], ![3, 75, 87, 273, 285], 3272493/10^8, 218484114/10^8⟩
theorem cell258_ok : cell258.linearCheck = true ∨ cell258.check = true :=
  Or.inl (by decide +kernel)

def cell259 : QuadraticCell :=
  ⟨96, ![0, 12, 14, 62, 64], ![3, 75, 87, 375, 387], 3272493/10^8, 221487747/10^8⟩
theorem cell259_ok : cell259.linearCheck = true ∨ cell259.check = true :=
  Or.inl (by decide +kernel)

def cell260 : QuadraticCell :=
  ⟨96, ![0, 12, 14, 62, 65], ![3, 75, 87, 375, 393], 3272493/10^8, 227518695/10^8⟩
theorem cell260_ok : cell260.linearCheck = true ∨ cell260.check = true :=
  Or.inl (by decide +kernel)

def cell261 : QuadraticCell :=
  ⟨96, ![0, 12, 14, 63, 64], ![3, 75, 87, 381, 387], 3272493/10^8, 227141228/10^8⟩
theorem cell261_ok : cell261.linearCheck = true ∨ cell261.check = true :=
  Or.inl (by decide +kernel)

def cell262 : QuadraticCell :=
  ⟨96, ![0, 12, 15, 44, 46], ![3, 75, 93, 267, 279], 3272493/10^8, 230091717/10^8⟩
theorem cell262_ok : cell262.linearCheck = true ∨ cell262.check = true :=
  Or.inr (by decide +kernel)

def cell263 : QuadraticCell :=
  ⟨96, ![0, 12, 15, 44, 47], ![3, 75, 93, 267, 285], 3272493/10^8, 224386305/10^8⟩
theorem cell263_ok : cell263.linearCheck = true ∨ cell263.check = true :=
  Or.inl (by decide +kernel)

def cell264 : QuadraticCell :=
  ⟨96, ![0, 12, 15, 45, 45], ![3, 75, 93, 273, 273], 3272493/10^8, 229922703/10^8⟩
theorem cell264_ok : cell264.linearCheck = true ∨ cell264.check = true :=
  Or.inr (by decide +kernel)

def cell265 : QuadraticCell :=
  ⟨96, ![0, 12, 15, 45, 46], ![3, 75, 93, 273, 279], 3272493/10^8, 224012677/10^8⟩
theorem cell265_ok : cell265.linearCheck = true ∨ cell265.check = true :=
  Or.inl (by decide +kernel)

def cell266 : QuadraticCell :=
  ⟨96, ![0, 12, 15, 45, 47], ![3, 75, 93, 273, 285], 3272493/10^8, 218342862/10^8⟩
theorem cell266_ok : cell266.linearCheck = true ∨ cell266.check = true :=
  Or.inl (by decide +kernel)

def cell267 : QuadraticCell :=
  ⟨96, ![0, 12, 15, 62, 64], ![3, 75, 93, 375, 387], 3272493/10^8, 215884575/10^8⟩
theorem cell267_ok : cell267.linearCheck = true ∨ cell267.check = true :=
  Or.inl (by decide +kernel)

def cell268 : QuadraticCell :=
  ⟨96, ![0, 12, 15, 62, 65], ![3, 75, 93, 375, 393], 3272493/10^8, 221876484/10^8⟩
theorem cell268_ok : cell268.linearCheck = true ∨ cell268.check = true :=
  Or.inl (by decide +kernel)

def cell269 : QuadraticCell :=
  ⟨96, ![0, 12, 15, 63, 64], ![3, 75, 93, 381, 387], 3272493/10^8, 221487747/10^8⟩
theorem cell269_ok : cell269.linearCheck = true ∨ cell269.check = true :=
  Or.inl (by decide +kernel)

def cell270 : QuadraticCell :=
  ⟨96, ![0, 12, 15, 63, 65], ![3, 75, 93, 381, 393], 3272493/10^8, 227518695/10^8⟩
theorem cell270_ok : cell270.linearCheck = true ∨ cell270.check = true :=
  Or.inl (by decide +kernel)

def cell271 : QuadraticCell :=
  ⟨96, ![0, 12, 15, 64, 64], ![3, 75, 93, 387, 387], 3272493/10^8, 227342212/10^8⟩
theorem cell271_ok : cell271.linearCheck = true ∨ cell271.check = true :=
  Or.inl (by decide +kernel)

def cell272 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 30, 75], ![3, 75, 183, 183, 453], 3272493/10^8, 263430271/10^8⟩
theorem cell272_ok : cell272.linearCheck = true ∨ cell272.check = true :=
  Or.inl (by decide +kernel)

def cell273 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 30, 76], ![3, 75, 183, 183, 459], 3272493/10^8, 269479632/10^8⟩
theorem cell273_ok : cell273.linearCheck = true ∨ cell273.check = true :=
  Or.inl (by decide +kernel)

def cell274 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 30, 77], ![3, 75, 183, 183, 465], 3272493/10^8, 275696666/10^8⟩
theorem cell274_ok : cell274.linearCheck = true ∨ cell274.check = true :=
  Or.inl (by decide +kernel)

def cell275 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 31, 76], ![3, 75, 183, 189, 459], 3272493/10^8, 263056768/10^8⟩
theorem cell275_ok : cell275.linearCheck = true ∨ cell275.check = true :=
  Or.inl (by decide +kernel)

def cell276 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 31, 77], ![3, 75, 183, 189, 465], 3272493/10^8, 269264429/10^8⟩
theorem cell276_ok : cell276.linearCheck = true ∨ cell276.check = true :=
  Or.inl (by decide +kernel)

def cell277 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 32, 77], ![3, 75, 183, 195, 465], 3272493/10^8, 262770216/10^8⟩
theorem cell277_ok : cell277.linearCheck = true ∨ cell277.check = true :=
  Or.inl (by decide +kernel)

def cell278 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 32, 78], ![3, 75, 183, 195, 471], 3272493/10^8, 269106480/10^8⟩
theorem cell278_ok : cell278.linearCheck = true ∨ cell278.check = true :=
  Or.inl (by decide +kernel)

def cell279 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 32, 79], ![3, 75, 183, 195, 477], 3272493/10^8, 275542404/10^8⟩
theorem cell279_ok : cell279.linearCheck = true ∨ cell279.check = true :=
  Or.inl (by decide +kernel)

def cell280 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 33, 78], ![3, 75, 183, 201, 471], 3272493/10^8, 262572126/10^8⟩
theorem cell280_ok : cell280.linearCheck = true ∨ cell280.check = true :=
  Or.inl (by decide +kernel)

def cell281 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 33, 79], ![3, 75, 183, 201, 477], 3272493/10^8, 269006561/10^8⟩
theorem cell281_ok : cell281.linearCheck = true ∨ cell281.check = true :=
  Or.inl (by decide +kernel)

def cell282 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 34, 74], ![3, 75, 183, 207, 447], 3272493/10^8, 231666266/10^8⟩
theorem cell282_ok : cell282.linearCheck = true ∨ cell282.check = true :=
  Or.inr (by decide +kernel)

def cell283 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 35, 74], ![3, 75, 183, 213, 447], 3272493/10^8, 225127367/10^8⟩
theorem cell283_ok : cell283.linearCheck = true ∨ cell283.check = true :=
  Or.inl (by decide +kernel)

def cell284 : QuadraticCell :=
  ⟨96, ![0, 12, 30, 35, 75], ![3, 75, 183, 213, 453], 3272493/10^8, 230938842/10^8⟩
theorem cell284_ok : cell284.linearCheck = true ∨ cell284.check = true :=
  Or.inr (by decide +kernel)

def cell285 : QuadraticCell :=
  ⟨96, ![0, 12, 31, 31, 77], ![3, 75, 189, 189, 465], 3272493/10^8, 262837700/10^8⟩
theorem cell285_ok : cell285.linearCheck = true ∨ cell285.check = true :=
  Or.inl (by decide +kernel)

def cell286 : QuadraticCell :=
  ⟨96, ![0, 12, 31, 32, 78], ![3, 75, 189, 195, 471], 3272493/10^8, 262675887/10^8⟩
theorem cell286_ok : cell286.linearCheck = true ∨ cell286.check = true :=
  Or.inl (by decide +kernel)

def cell287 : QuadraticCell :=
  ⟨96, ![0, 12, 31, 32, 79], ![3, 75, 189, 195, 477], 3272493/10^8, 269106480/10^8⟩
theorem cell287_ok : cell287.linearCheck = true ∨ cell287.check = true :=
  Or.inl (by decide +kernel)

def cell288 : QuadraticCell :=
  ⟨96, ![0, 12, 31, 33, 74], ![3, 75, 189, 201, 447], 3272493/10^8, 231830210/10^8⟩
theorem cell288_ok : cell288.linearCheck = true ∨ cell288.check = true :=
  Or.inr (by decide +kernel)

def cell289 : QuadraticCell :=
  ⟨96, ![0, 12, 31, 33, 79], ![3, 75, 189, 201, 477], 3272493/10^8, 262572126/10^8⟩
theorem cell289_ok : cell289.linearCheck = true ∨ cell289.check = true :=
  Or.inl (by decide +kernel)

def cell290 : QuadraticCell :=
  ⟨96, ![0, 12, 31, 34, 74], ![3, 75, 189, 207, 447], 3272493/10^8, 225289998/10^8⟩
theorem cell290_ok : cell290.linearCheck = true ∨ cell290.check = true :=
  Or.inl (by decide +kernel)

def cell291 : QuadraticCell :=
  ⟨96, ![0, 12, 31, 34, 75], ![3, 75, 189, 207, 453], 3272493/10^8, 231078871/10^8⟩
theorem cell291_ok : cell291.linearCheck = true ∨ cell291.check = true :=
  Or.inr (by decide +kernel)

def cell292 : QuadraticCell :=
  ⟨96, ![0, 12, 31, 35, 74], ![3, 75, 189, 213, 447], 3272493/10^8, 218749584/10^8⟩
theorem cell292_ok : cell292.linearCheck = true ∨ cell292.check = true :=
  Or.inl (by decide +kernel)

def cell293 : QuadraticCell :=
  ⟨96, ![0, 12, 31, 35, 75], ![3, 75, 189, 213, 453], 3272493/10^8, 224541918/10^8⟩
theorem cell293_ok : cell293.linearCheck = true ∨ cell293.check = true :=
  Or.inl (by decide +kernel)

def cell294 : QuadraticCell :=
  ⟨96, ![0, 12, 32, 32, 74], ![3, 75, 195, 195, 447], 3272493/10^8, 231886491/10^8⟩
theorem cell294_ok : cell294.linearCheck = true ∨ cell294.check = true :=
  Or.inr (by decide +kernel)

def cell295 : QuadraticCell :=
  ⟨96, ![0, 12, 32, 32, 79], ![3, 75, 195, 195, 477], 3272493/10^8, 262609756/10^8⟩
theorem cell295_ok : cell295.linearCheck = true ∨ cell295.check = true :=
  Or.inl (by decide +kernel)

def cell296 : QuadraticCell :=
  ⟨96, ![0, 12, 32, 33, 74], ![3, 75, 195, 201, 447], 3272493/10^8, 225376313/10^8⟩
theorem cell296_ok : cell296.linearCheck = true ∨ cell296.check = true :=
  Or.inl (by decide +kernel)

def cell297 : QuadraticCell :=
  ⟨96, ![0, 12, 32, 33, 75], ![3, 75, 195, 201, 453], 3272493/10^8, 231153752/10^8⟩
theorem cell297_ok : cell297.linearCheck = true ∨ cell297.check = true :=
  Or.inr (by decide +kernel)

def cell298 : QuadraticCell :=
  ⟨96, ![0, 12, 32, 34, 76], ![3, 75, 195, 207, 459], 3272493/10^8, 230609175/10^8⟩
theorem cell298_ok : cell298.linearCheck = true ∨ cell298.check = true :=
  Or.inr (by decide +kernel)

def cell299 : QuadraticCell :=
  ⟨96, ![0, 12, 32, 35, 76], ![3, 75, 195, 213, 459], 3272493/10^8, 224074555/10^8⟩
theorem cell299_ok : cell299.linearCheck = true ∨ cell299.check = true :=
  Or.inl (by decide +kernel)

def cell300 : QuadraticCell :=
  ⟨96, ![0, 12, 32, 35, 77], ![3, 75, 195, 213, 465], 3272493/10^8, 230256430/10^8⟩
theorem cell300_ok : cell300.linearCheck = true ∨ cell300.check = true :=
  Or.inr (by decide +kernel)

def cell301 : QuadraticCell :=
  ⟨96, ![0, 12, 33, 33, 74], ![3, 75, 201, 201, 447], 3272493/10^8, 218868142/10^8⟩
theorem cell301_ok : cell301.linearCheck = true ∨ cell301.check = true :=
  Or.inl (by decide +kernel)

def cell302 : QuadraticCell :=
  ⟨96, ![0, 12, 33, 33, 75], ![3, 75, 201, 201, 453], 3272493/10^8, 224636850/10^8⟩
theorem cell302_ok : cell302.linearCheck = true ∨ cell302.check = true :=
  Or.inl (by decide +kernel)

def cell303 : QuadraticCell :=
  ⟨96, ![0, 12, 33, 33, 76], ![3, 75, 201, 201, 459], 3272493/10^8, 230629222/10^8⟩
theorem cell303_ok : cell303.linearCheck = true ∨ cell303.check = true :=
  Or.inr (by decide +kernel)

def cell304 : QuadraticCell :=
  ⟨96, ![0, 12, 33, 34, 76], ![3, 75, 201, 207, 459], 3272493/10^8, 224086167/10^8⟩
theorem cell304_ok : cell304.linearCheck = true ∨ cell304.check = true :=
  Or.inl (by decide +kernel)

def cell305 : QuadraticCell :=
  ⟨96, ![0, 12, 33, 34, 77], ![3, 75, 201, 207, 465], 3272493/10^8, 230259911/10^8⟩
theorem cell305_ok : cell305.linearCheck = true ∨ cell305.check = true :=
  Or.inr (by decide +kernel)

def cell306 : QuadraticCell :=
  ⟨96, ![0, 12, 33, 35, 76], ![3, 75, 201, 213, 459], 3272493/10^8, 217550766/10^8⟩
theorem cell306_ok : cell306.linearCheck = true ∨ cell306.check = true :=
  Or.inl (by decide +kernel)

def cell307 : QuadraticCell :=
  ⟨96, ![0, 12, 33, 35, 77], ![3, 75, 201, 213, 465], 3272493/10^8, 223728022/10^8⟩
theorem cell307_ok : cell307.linearCheck = true ∨ cell307.check = true :=
  Or.inl (by decide +kernel)

def cell308 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 40, 44], ![3, 81, 81, 243, 267], 3272493/10^8, 267968696/10^8⟩
theorem cell308_ok : cell308.linearCheck = true ∨ cell308.check = true :=
  Or.inl (by decide +kernel)

def cell309 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 40, 45], ![3, 81, 81, 243, 273], 3272493/10^8, 261851751/10^8⟩
theorem cell309_ok : cell309.linearCheck = true ∨ cell309.check = true :=
  Or.inl (by decide +kernel)

def cell310 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 41, 44], ![3, 81, 81, 249, 267], 3272493/10^8, 261456429/10^8⟩
theorem cell310_ok : cell310.linearCheck = true ∨ cell310.check = true :=
  Or.inl (by decide +kernel)

def cell311 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 42, 42], ![3, 81, 81, 255, 255], 3272493/10^8, 267642074/10^8⟩
theorem cell311_ok : cell311.linearCheck = true ∨ cell311.check = true :=
  Or.inl (by decide +kernel)

def cell312 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 42, 43], ![3, 81, 81, 255, 261], 3272493/10^8, 261262319/10^8⟩
theorem cell312_ok : cell312.linearCheck = true ∨ cell312.check = true :=
  Or.inr (by decide +kernel)

def cell313 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 44, 46], ![3, 81, 81, 267, 279], 3272493/10^8, 230488064/10^8⟩
theorem cell313_ok : cell313.linearCheck = true ∨ cell313.check = true :=
  Or.inr (by decide +kernel)

def cell314 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 44, 47], ![3, 81, 81, 267, 285], 3272493/10^8, 224877811/10^8⟩
theorem cell314_ok : cell314.linearCheck = true ∨ cell314.check = true :=
  Or.inl (by decide +kernel)

def cell315 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 45, 45], ![3, 81, 81, 273, 273], 3272493/10^8, 230307861/10^8⟩
theorem cell315_ok : cell315.linearCheck = true ∨ cell315.check = true :=
  Or.inr (by decide +kernel)

def cell316 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 45, 46], ![3, 81, 81, 273, 279], 3272493/10^8, 224481760/10^8⟩
theorem cell316_ok : cell316.linearCheck = true ∨ cell316.check = true :=
  Or.inl (by decide +kernel)

def cell317 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 45, 47], ![3, 81, 81, 273, 285], 3272493/10^8, 218911518/10^8⟩
theorem cell317_ok : cell317.linearCheck = true ∨ cell317.check = true :=
  Or.inl (by decide +kernel)

def cell318 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 62, 62], ![3, 81, 81, 375, 375], 3272493/10^8, 210381978/10^8⟩
theorem cell318_ok : cell318.linearCheck = true ∨ cell318.check = true :=
  Or.inl (by decide +kernel)

def cell319 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 62, 63], ![3, 81, 81, 375, 381], 3272493/10^8, 215931328/10^8⟩
theorem cell319_ok : cell319.linearCheck = true ∨ cell319.check = true :=
  Or.inl (by decide +kernel)

def cell320 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 62, 64], ![3, 81, 81, 375, 387], 3272493/10^8, 221741442/10^8⟩
theorem cell320_ok : cell320.linearCheck = true ∨ cell320.check = true :=
  Or.inl (by decide +kernel)

def cell321 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 62, 65], ![3, 81, 81, 375, 393], 3272493/10^8, 227768466/10^8⟩
theorem cell321_ok : cell321.linearCheck = true ∨ cell321.check = true :=
  Or.inl (by decide +kernel)

def cell322 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 63, 63], ![3, 81, 81, 381, 381], 3272493/10^8, 221534971/10^8⟩
theorem cell322_ok : cell322.linearCheck = true ∨ cell322.check = true :=
  Or.inl (by decide +kernel)

def cell323 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 63, 64], ![3, 81, 81, 381, 387], 3272493/10^8, 227389824/10^8⟩
theorem cell323_ok : cell323.linearCheck = true ∨ cell323.check = true :=
  Or.inl (by decide +kernel)

def cell324 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 66, 67], ![3, 81, 81, 399, 405], 3272493/10^8, 264443746/10^8⟩
theorem cell324_ok : cell324.linearCheck = true ∨ cell324.check = true :=
  Or.inl (by decide +kernel)

def cell325 : QuadraticCell :=
  ⟨96, ![0, 13, 13, 67, 67], ![3, 81, 81, 405, 405], 3272493/10^8, 270849639/10^8⟩
theorem cell325_ok : cell325.linearCheck = true ∨ cell325.check = true :=
  Or.inl (by decide +kernel)

def cell326 : QuadraticCell :=
  ⟨96, ![0, 13, 14, 44, 46], ![3, 81, 87, 267, 279], 3272493/10^8, 230944661/10^8⟩
theorem cell326_ok : cell326.linearCheck = true ∨ cell326.check = true :=
  Or.inr (by decide +kernel)

def cell327 : QuadraticCell :=
  ⟨96, ![0, 13, 14, 44, 47], ![3, 81, 87, 267, 285], 3272493/10^8, 225240178/10^8⟩
theorem cell327_ok : cell327.linearCheck = true ∨ cell327.check = true :=
  Or.inl (by decide +kernel)

def cell328 : QuadraticCell :=
  ⟨96, ![0, 13, 14, 45, 45], ![3, 81, 87, 273, 273], 3272493/10^8, 230775524/10^8⟩
theorem cell328_ok : cell328.linearCheck = true ∨ cell328.check = true :=
  Or.inr (by decide +kernel)

def cell329 : QuadraticCell :=
  ⟨96, ![0, 13, 14, 45, 46], ![3, 81, 87, 273, 279], 3272493/10^8, 224866339/10^8⟩
theorem cell329_ok : cell329.linearCheck = true ∨ cell329.check = true :=
  Or.inl (by decide +kernel)

def cell330 : QuadraticCell :=
  ⟨96, ![0, 13, 14, 45, 47], ![3, 81, 87, 273, 285], 3272493/10^8, 219197359/10^8⟩
theorem cell330_ok : cell330.linearCheck = true ∨ cell330.check = true :=
  Or.inl (by decide +kernel)

def cell331 : QuadraticCell :=
  ⟨96, ![0, 13, 14, 62, 64], ![3, 81, 87, 375, 387], 3272493/10^8, 216380298/10^8⟩
theorem cell331_ok : cell331.linearCheck = true ∨ cell331.check = true :=
  Or.inl (by decide +kernel)

def cell332 : QuadraticCell :=
  ⟨96, ![0, 13, 14, 62, 65], ![3, 81, 87, 375, 393], 3272493/10^8, 222363763/10^8⟩
theorem cell332_ok : cell332.linearCheck = true ∨ cell332.check = true :=
  Or.inl (by decide +kernel)

def cell333 : QuadraticCell :=
  ⟨96, ![0, 13, 14, 63, 64], ![3, 81, 87, 381, 387], 3272493/10^8, 221972607/10^8⟩
theorem cell333_ok : cell333.linearCheck = true ∨ cell333.check = true :=
  Or.inl (by decide +kernel)

def cell334 : QuadraticCell :=
  ⟨96, ![0, 13, 14, 63, 65], ![3, 81, 87, 381, 393], 3272493/10^8, 227995523/10^8⟩
theorem cell334_ok : cell334.linearCheck = true ∨ cell334.check = true :=
  Or.inl (by decide +kernel)

def cell335 : QuadraticCell :=
  ⟨96, ![0, 13, 14, 64, 64], ![3, 81, 87, 387, 387], 3272493/10^8, 227817821/10^8⟩
theorem cell335_ok : cell335.linearCheck = true ∨ cell335.check = true :=
  Or.inl (by decide +kernel)

def cell336 : QuadraticCell :=
  ⟨96, ![0, 13, 15, 44, 46], ![3, 81, 93, 267, 279], 3272493/10^8, 231158474/10^8⟩
theorem cell336_ok : cell336.linearCheck = true ∨ cell336.check = true :=
  Or.inr (by decide +kernel)

def cell337 : QuadraticCell :=
  ⟨96, ![0, 13, 15, 44, 47], ![3, 81, 93, 267, 285], 3272493/10^8, 225364416/10^8⟩
theorem cell337_ok : cell337.linearCheck = true ∨ cell337.check = true :=
  Or.inl (by decide +kernel)

def cell338 : QuadraticCell :=
  ⟨96, ![0, 13, 15, 45, 45], ![3, 81, 93, 273, 273], 3272493/10^8, 231000542/10^8⟩
theorem cell338_ok : cell338.linearCheck = true ∨ cell338.check = true :=
  Or.inr (by decide +kernel)

def cell339 : QuadraticCell :=
  ⟨96, ![0, 13, 15, 45, 46], ![3, 81, 93, 273, 279], 3272493/10^8, 225013110/10^8⟩
theorem cell339_ok : cell339.linearCheck = true ∨ cell339.check = true :=
  Or.inl (by decide +kernel)

def cell340 : QuadraticCell :=
  ⟨96, ![0, 13, 15, 45, 47], ![3, 81, 93, 273, 285], 3272493/10^8, 219250290/10^8⟩
theorem cell340_ok : cell340.linearCheck = true ∨ cell340.check = true :=
  Or.inl (by decide +kernel)

def cell341 : QuadraticCell :=
  ⟨96, ![0, 13, 15, 62, 64], ![3, 81, 93, 375, 387], 3272493/10^8, 210842765/10^8⟩
theorem cell341_ok : cell341.linearCheck = true ∨ cell341.check = true :=
  Or.inl (by decide +kernel)

def cell342 : QuadraticCell :=
  ⟨96, ![0, 13, 15, 62, 65], ![3, 81, 93, 375, 393], 3272493/10^8, 216783234/10^8⟩
theorem cell342_ok : cell342.linearCheck = true ∨ cell342.check = true :=
  Or.inl (by decide +kernel)

def cell343 : QuadraticCell :=
  ⟨96, ![0, 13, 15, 63, 64], ![3, 81, 93, 381, 387], 3272493/10^8, 216380298/10^8⟩
theorem cell343_ok : cell343.linearCheck = true ∨ cell343.check = true :=
  Or.inl (by decide +kernel)

def cell344 : QuadraticCell :=
  ⟨96, ![0, 13, 15, 63, 65], ![3, 81, 93, 381, 393], 3272493/10^8, 222363763/10^8⟩
theorem cell344_ok : cell344.linearCheck = true ∨ cell344.check = true :=
  Or.inl (by decide +kernel)

def cell345 : QuadraticCell :=
  ⟨96, ![0, 13, 15, 64, 64], ![3, 81, 93, 387, 387], 3272493/10^8, 222180321/10^8⟩
theorem cell345_ok : cell345.linearCheck = true ∨ cell345.check = true :=
  Or.inl (by decide +kernel)

def cell346 : QuadraticCell :=
  ⟨96, ![0, 13, 15, 64, 65], ![3, 81, 93, 387, 393], 3272493/10^8, 228198957/10^8⟩
theorem cell346_ok : cell346.linearCheck = true ∨ cell346.check = true :=
  Or.inl (by decide +kernel)

def cell347 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 30, 75], ![3, 81, 183, 183, 453], 3272493/10^8, 262253111/10^8⟩
theorem cell347_ok : cell347.linearCheck = true ∨ cell347.check = true :=
  Or.inl (by decide +kernel)

def cell348 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 30, 76], ![3, 81, 183, 183, 459], 3272493/10^8, 268240336/10^8⟩
theorem cell348_ok : cell348.linearCheck = true ∨ cell348.check = true :=
  Or.inl (by decide +kernel)

def cell349 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 30, 77], ![3, 81, 183, 183, 465], 3272493/10^8, 274407427/10^8⟩
theorem cell349_ok : cell349.linearCheck = true ∨ cell349.check = true :=
  Or.inl (by decide +kernel)

def cell350 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 31, 76], ![3, 81, 183, 189, 459], 3272493/10^8, 261849658/10^8⟩
theorem cell350_ok : cell350.linearCheck = true ∨ cell350.check = true :=
  Or.inl (by decide +kernel)

def cell351 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 31, 77], ![3, 81, 183, 189, 465], 3272493/10^8, 268005394/10^8⟩
theorem cell351_ok : cell351.linearCheck = true ∨ cell351.check = true :=
  Or.inl (by decide +kernel)

def cell352 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 32, 77], ![3, 81, 183, 195, 465], 3272493/10^8, 261532548/10^8⟩
theorem cell352_ok : cell352.linearCheck = true ∨ cell352.check = true :=
  Or.inl (by decide +kernel)

def cell353 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 32, 78], ![3, 81, 183, 195, 471], 3272493/10^8, 267827381/10^8⟩
theorem cell353_ok : cell353.linearCheck = true ∨ cell353.check = true :=
  Or.inl (by decide +kernel)

def cell354 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 32, 79], ![3, 81, 183, 195, 477], 3272493/10^8, 274233570/10^8⟩
theorem cell354_ok : cell354.linearCheck = true ∨ cell354.check = true :=
  Or.inl (by decide +kernel)

def cell355 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 33, 78], ![3, 81, 183, 201, 471], 3272493/10^8, 261303455/10^8⟩
theorem cell355_ok : cell355.linearCheck = true ∨ cell355.check = true :=
  Or.inr (by decide +kernel)

def cell356 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 33, 79], ![3, 81, 183, 201, 477], 3272493/10^8, 267707173/10^8⟩
theorem cell356_ok : cell356.linearCheck = true ∨ cell356.check = true :=
  Or.inl (by decide +kernel)

def cell357 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 34, 74], ![3, 81, 183, 207, 447], 3272493/10^8, 230655065/10^8⟩
theorem cell357_ok : cell357.linearCheck = true ∨ cell357.check = true :=
  Or.inr (by decide +kernel)

def cell358 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 35, 74], ![3, 81, 183, 213, 447], 3272493/10^8, 224111603/10^8⟩
theorem cell358_ok : cell358.linearCheck = true ∨ cell358.check = true :=
  Or.inl (by decide +kernel)

def cell359 : QuadraticCell :=
  ⟨96, ![0, 13, 30, 35, 75], ![3, 81, 183, 213, 453], 3272493/10^8, 229835357/10^8⟩
theorem cell359_ok : cell359.linearCheck = true ∨ cell359.check = true :=
  Or.inr (by decide +kernel)

def cell360 : QuadraticCell :=
  ⟨96, ![0, 13, 31, 31, 77], ![3, 81, 189, 189, 465], 3272493/10^8, 261610377/10^8⟩
theorem cell360_ok : cell360.linearCheck = true ∨ cell360.check = true :=
  Or.inl (by decide +kernel)

def cell361 : QuadraticCell :=
  ⟨96, ![0, 13, 31, 32, 78], ![3, 81, 189, 195, 471], 3272493/10^8, 261428010/10^8⟩
theorem cell361_ok : cell361.linearCheck = true ∨ cell361.check = true :=
  Or.inl (by decide +kernel)

def cell362 : QuadraticCell :=
  ⟨96, ![0, 13, 31, 32, 79], ![3, 81, 189, 195, 477], 3272493/10^8, 267827381/10^8⟩
theorem cell362_ok : cell362.linearCheck = true ∨ cell362.check = true :=
  Or.inl (by decide +kernel)

def cell363 : QuadraticCell :=
  ⟨96, ![0, 13, 31, 33, 74], ![3, 81, 189, 201, 447], 3272493/10^8, 230854526/10^8⟩
theorem cell363_ok : cell363.linearCheck = true ∨ cell363.check = true :=
  Or.inr (by decide +kernel)

def cell364 : QuadraticCell :=
  ⟨96, ![0, 13, 31, 33, 79], ![3, 81, 189, 201, 477], 3272493/10^8, 261303455/10^8⟩
theorem cell364_ok : cell364.linearCheck = true ∨ cell364.check = true :=
  Or.inr (by decide +kernel)

def cell365 : QuadraticCell :=
  ⟨96, ![0, 13, 31, 34, 74], ![3, 81, 189, 207, 447], 3272493/10^8, 224323110/10^8⟩
theorem cell365_ok : cell365.linearCheck = true ∨ cell365.check = true :=
  Or.inl (by decide +kernel)

def cell366 : QuadraticCell :=
  ⟨96, ![0, 13, 31, 34, 75], ![3, 81, 189, 207, 453], 3272493/10^8, 230023005/10^8⟩
theorem cell366_ok : cell366.linearCheck = true ∨ cell366.check = true :=
  Or.inr (by decide +kernel)

def cell367 : QuadraticCell :=
  ⟨96, ![0, 13, 31, 35, 74], ![3, 81, 189, 213, 447], 3272493/10^8, 217779323/10^8⟩
theorem cell367_ok : cell367.linearCheck = true ∨ cell367.check = true :=
  Or.inl (by decide +kernel)

def cell368 : QuadraticCell :=
  ⟨96, ![0, 13, 31, 35, 75], ![3, 81, 189, 213, 453], 3272493/10^8, 223480178/10^8⟩
theorem cell368_ok : cell368.linearCheck = true ∨ cell368.check = true :=
  Or.inl (by decide +kernel)

def cell369 : QuadraticCell :=
  ⟨96, ![0, 13, 32, 32, 74], ![3, 81, 195, 195, 447], 3272493/10^8, 230922658/10^8⟩
theorem cell369_ok : cell369.linearCheck = true ∨ cell369.check = true :=
  Or.inr (by decide +kernel)

def cell370 : QuadraticCell :=
  ⟨96, ![0, 13, 32, 32, 79], ![3, 81, 195, 195, 477], 3272493/10^8, 261351529/10^8⟩
theorem cell370_ok : cell370.linearCheck = true ∨ cell370.check = true :=
  Or.inl (by decide +kernel)

def cell371 : QuadraticCell :=
  ⟨96, ![0, 13, 32, 33, 74], ![3, 81, 195, 201, 447], 3272493/10^8, 224433906/10^8⟩
theorem cell371_ok : cell371.linearCheck = true ∨ cell371.check = true :=
  Or.inl (by decide +kernel)

def cell372 : QuadraticCell :=
  ⟨96, ![0, 13, 32, 33, 75], ![3, 81, 195, 201, 453], 3272493/10^8, 230121742/10^8⟩
theorem cell372_ok : cell372.linearCheck = true ∨ cell372.check = true :=
  Or.inr (by decide +kernel)

def cell373 : QuadraticCell :=
  ⟨96, ![0, 13, 32, 34, 76], ![3, 81, 195, 207, 459], 3272493/10^8, 229507468/10^8⟩
theorem cell373_ok : cell373.linearCheck = true ∨ cell373.check = true :=
  Or.inr (by decide +kernel)

def cell374 : QuadraticCell :=
  ⟨96, ![0, 13, 32, 35, 76], ![3, 81, 195, 213, 459], 3272493/10^8, 222965629/10^8⟩
theorem cell374_ok : cell374.linearCheck = true ∨ cell374.check = true :=
  Or.inl (by decide +kernel)

def cell375 : QuadraticCell :=
  ⟨96, ![0, 13, 32, 35, 77], ![3, 81, 195, 213, 465], 3272493/10^8, 229083974/10^8⟩
theorem cell375_ok : cell375.linearCheck = true ∨ cell375.check = true :=
  Or.inr (by decide +kernel)

def cell376 : QuadraticCell :=
  ⟨96, ![0, 13, 33, 33, 74], ![3, 81, 201, 201, 447], 3272493/10^8, 217948446/10^8⟩
theorem cell376_ok : cell376.linearCheck = true ∨ cell376.check = true :=
  Or.inl (by decide +kernel)

def cell377 : QuadraticCell :=
  ⟨96, ![0, 13, 33, 33, 75], ![3, 81, 201, 201, 453], 3272493/10^8, 223624327/10^8⟩
theorem cell377_ok : cell377.linearCheck = true ∨ cell377.check = true :=
  Or.inl (by decide +kernel)

def cell378 : QuadraticCell :=
  ⟨96, ![0, 13, 33, 33, 76], ![3, 81, 201, 201, 459], 3272493/10^8, 229539501/10^8⟩
theorem cell378_ok : cell378.linearCheck = true ∨ cell378.check = true :=
  Or.inr (by decide +kernel)

def cell379 : QuadraticCell :=
  ⟨96, ![0, 13, 33, 34, 76], ![3, 81, 201, 207, 459], 3272493/10^8, 223001935/10^8⟩
theorem cell379_ok : cell379.linearCheck = true ∨ cell379.check = true :=
  Or.inl (by decide +kernel)

def cell380 : QuadraticCell :=
  ⟨96, ![0, 13, 33, 34, 77], ![3, 81, 201, 207, 465], 3272493/10^8, 229111452/10^8⟩
theorem cell380_ok : cell380.linearCheck = true ∨ cell380.check = true :=
  Or.inr (by decide +kernel)

def cell381 : QuadraticCell :=
  ⟨96, ![0, 13, 33, 35, 76], ![3, 81, 201, 213, 459], 3272493/10^8, 216459619/10^8⟩
theorem cell381_ok : cell381.linearCheck = true ∨ cell381.check = true :=
  Or.inl (by decide +kernel)

def cell382 : QuadraticCell :=
  ⟨96, ![0, 13, 33, 35, 77], ![3, 81, 201, 213, 465], 3272493/10^8, 222570972/10^8⟩
theorem cell382_ok : cell382.linearCheck = true ∨ cell382.check = true :=
  Or.inl (by decide +kernel)

def cell383 : QuadraticCell :=
  ⟨96, ![0, 14, 32, 32, 74], ![3, 87, 195, 195, 447], 3272493/10^8, 229716813/10^8⟩
theorem cell383_ok : cell383.linearCheck = true ∨ cell383.check = true :=
  Or.inr (by decide +kernel)

def part0 : List QuadraticCell := [cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9, cell10, cell11]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell0_ok
  · exact cell1_ok
  · exact cell2_ok
  · exact cell3_ok
  · exact cell4_ok
  · exact cell5_ok
  · exact cell6_ok
  · exact cell7_ok
  · exact cell8_ok
  · exact cell9_ok
  · exact cell10_ok
  · exact cell11_ok

def part1 : List QuadraticCell := [cell12, cell13, cell14, cell15, cell16, cell17, cell18, cell19, cell20, cell21, cell22, cell23]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell12_ok
  · exact cell13_ok
  · exact cell14_ok
  · exact cell15_ok
  · exact cell16_ok
  · exact cell17_ok
  · exact cell18_ok
  · exact cell19_ok
  · exact cell20_ok
  · exact cell21_ok
  · exact cell22_ok
  · exact cell23_ok

def part2 : List QuadraticCell := [cell24, cell25, cell26, cell27, cell28, cell29, cell30, cell31, cell32, cell33, cell34, cell35]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell24_ok
  · exact cell25_ok
  · exact cell26_ok
  · exact cell27_ok
  · exact cell28_ok
  · exact cell29_ok
  · exact cell30_ok
  · exact cell31_ok
  · exact cell32_ok
  · exact cell33_ok
  · exact cell34_ok
  · exact cell35_ok

def part3 : List QuadraticCell := [cell36, cell37, cell38, cell39, cell40, cell41, cell42, cell43, cell44, cell45, cell46, cell47]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell36_ok
  · exact cell37_ok
  · exact cell38_ok
  · exact cell39_ok
  · exact cell40_ok
  · exact cell41_ok
  · exact cell42_ok
  · exact cell43_ok
  · exact cell44_ok
  · exact cell45_ok
  · exact cell46_ok
  · exact cell47_ok

def part4 : List QuadraticCell := [cell48, cell49, cell50, cell51, cell52, cell53, cell54, cell55, cell56, cell57, cell58, cell59]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell48_ok
  · exact cell49_ok
  · exact cell50_ok
  · exact cell51_ok
  · exact cell52_ok
  · exact cell53_ok
  · exact cell54_ok
  · exact cell55_ok
  · exact cell56_ok
  · exact cell57_ok
  · exact cell58_ok
  · exact cell59_ok

def part5 : List QuadraticCell := [cell60, cell61, cell62, cell63, cell64, cell65, cell66, cell67, cell68, cell69, cell70, cell71]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell60_ok
  · exact cell61_ok
  · exact cell62_ok
  · exact cell63_ok
  · exact cell64_ok
  · exact cell65_ok
  · exact cell66_ok
  · exact cell67_ok
  · exact cell68_ok
  · exact cell69_ok
  · exact cell70_ok
  · exact cell71_ok

def part6 : List QuadraticCell := [cell72, cell73, cell74, cell75, cell76, cell77, cell78, cell79, cell80, cell81, cell82, cell83]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell72_ok
  · exact cell73_ok
  · exact cell74_ok
  · exact cell75_ok
  · exact cell76_ok
  · exact cell77_ok
  · exact cell78_ok
  · exact cell79_ok
  · exact cell80_ok
  · exact cell81_ok
  · exact cell82_ok
  · exact cell83_ok

def part7 : List QuadraticCell := [cell84, cell85, cell86, cell87, cell88, cell89, cell90, cell91, cell92, cell93, cell94, cell95]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell84_ok
  · exact cell85_ok
  · exact cell86_ok
  · exact cell87_ok
  · exact cell88_ok
  · exact cell89_ok
  · exact cell90_ok
  · exact cell91_ok
  · exact cell92_ok
  · exact cell93_ok
  · exact cell94_ok
  · exact cell95_ok

def part8 : List QuadraticCell := [cell96, cell97, cell98, cell99, cell100, cell101, cell102, cell103, cell104, cell105, cell106, cell107]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell96_ok
  · exact cell97_ok
  · exact cell98_ok
  · exact cell99_ok
  · exact cell100_ok
  · exact cell101_ok
  · exact cell102_ok
  · exact cell103_ok
  · exact cell104_ok
  · exact cell105_ok
  · exact cell106_ok
  · exact cell107_ok

def part9 : List QuadraticCell := [cell108, cell109, cell110, cell111, cell112, cell113, cell114, cell115, cell116, cell117, cell118, cell119]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell108_ok
  · exact cell109_ok
  · exact cell110_ok
  · exact cell111_ok
  · exact cell112_ok
  · exact cell113_ok
  · exact cell114_ok
  · exact cell115_ok
  · exact cell116_ok
  · exact cell117_ok
  · exact cell118_ok
  · exact cell119_ok

def part10 : List QuadraticCell := [cell120, cell121, cell122, cell123, cell124, cell125, cell126, cell127, cell128, cell129, cell130, cell131]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell120_ok
  · exact cell121_ok
  · exact cell122_ok
  · exact cell123_ok
  · exact cell124_ok
  · exact cell125_ok
  · exact cell126_ok
  · exact cell127_ok
  · exact cell128_ok
  · exact cell129_ok
  · exact cell130_ok
  · exact cell131_ok

def part11 : List QuadraticCell := [cell132, cell133, cell134, cell135, cell136, cell137, cell138, cell139, cell140, cell141, cell142, cell143]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell132_ok
  · exact cell133_ok
  · exact cell134_ok
  · exact cell135_ok
  · exact cell136_ok
  · exact cell137_ok
  · exact cell138_ok
  · exact cell139_ok
  · exact cell140_ok
  · exact cell141_ok
  · exact cell142_ok
  · exact cell143_ok

def part12 : List QuadraticCell := [cell144, cell145, cell146, cell147, cell148, cell149, cell150, cell151, cell152, cell153, cell154, cell155]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell144_ok
  · exact cell145_ok
  · exact cell146_ok
  · exact cell147_ok
  · exact cell148_ok
  · exact cell149_ok
  · exact cell150_ok
  · exact cell151_ok
  · exact cell152_ok
  · exact cell153_ok
  · exact cell154_ok
  · exact cell155_ok

def part13 : List QuadraticCell := [cell156, cell157, cell158, cell159, cell160, cell161, cell162, cell163, cell164, cell165, cell166, cell167]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell156_ok
  · exact cell157_ok
  · exact cell158_ok
  · exact cell159_ok
  · exact cell160_ok
  · exact cell161_ok
  · exact cell162_ok
  · exact cell163_ok
  · exact cell164_ok
  · exact cell165_ok
  · exact cell166_ok
  · exact cell167_ok

def part14 : List QuadraticCell := [cell168, cell169, cell170, cell171, cell172, cell173, cell174, cell175, cell176, cell177, cell178, cell179]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell168_ok
  · exact cell169_ok
  · exact cell170_ok
  · exact cell171_ok
  · exact cell172_ok
  · exact cell173_ok
  · exact cell174_ok
  · exact cell175_ok
  · exact cell176_ok
  · exact cell177_ok
  · exact cell178_ok
  · exact cell179_ok

def part15 : List QuadraticCell := [cell180, cell181, cell182, cell183, cell184, cell185, cell186, cell187, cell188, cell189, cell190, cell191]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell180_ok
  · exact cell181_ok
  · exact cell182_ok
  · exact cell183_ok
  · exact cell184_ok
  · exact cell185_ok
  · exact cell186_ok
  · exact cell187_ok
  · exact cell188_ok
  · exact cell189_ok
  · exact cell190_ok
  · exact cell191_ok

def part16 : List QuadraticCell := [cell192, cell193, cell194, cell195, cell196, cell197, cell198, cell199, cell200, cell201, cell202, cell203]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell192_ok
  · exact cell193_ok
  · exact cell194_ok
  · exact cell195_ok
  · exact cell196_ok
  · exact cell197_ok
  · exact cell198_ok
  · exact cell199_ok
  · exact cell200_ok
  · exact cell201_ok
  · exact cell202_ok
  · exact cell203_ok

def part17 : List QuadraticCell := [cell204, cell205, cell206, cell207, cell208, cell209, cell210, cell211, cell212, cell213, cell214, cell215]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell204_ok
  · exact cell205_ok
  · exact cell206_ok
  · exact cell207_ok
  · exact cell208_ok
  · exact cell209_ok
  · exact cell210_ok
  · exact cell211_ok
  · exact cell212_ok
  · exact cell213_ok
  · exact cell214_ok
  · exact cell215_ok

def part18 : List QuadraticCell := [cell216, cell217, cell218, cell219, cell220, cell221, cell222, cell223, cell224, cell225, cell226, cell227]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell216_ok
  · exact cell217_ok
  · exact cell218_ok
  · exact cell219_ok
  · exact cell220_ok
  · exact cell221_ok
  · exact cell222_ok
  · exact cell223_ok
  · exact cell224_ok
  · exact cell225_ok
  · exact cell226_ok
  · exact cell227_ok

def part19 : List QuadraticCell := [cell228, cell229, cell230, cell231, cell232, cell233, cell234, cell235, cell236, cell237, cell238, cell239]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell228_ok
  · exact cell229_ok
  · exact cell230_ok
  · exact cell231_ok
  · exact cell232_ok
  · exact cell233_ok
  · exact cell234_ok
  · exact cell235_ok
  · exact cell236_ok
  · exact cell237_ok
  · exact cell238_ok
  · exact cell239_ok

def part20 : List QuadraticCell := [cell240, cell241, cell242, cell243, cell244, cell245, cell246, cell247, cell248, cell249, cell250, cell251]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell240_ok
  · exact cell241_ok
  · exact cell242_ok
  · exact cell243_ok
  · exact cell244_ok
  · exact cell245_ok
  · exact cell246_ok
  · exact cell247_ok
  · exact cell248_ok
  · exact cell249_ok
  · exact cell250_ok
  · exact cell251_ok

def part21 : List QuadraticCell := [cell252, cell253, cell254, cell255, cell256, cell257, cell258, cell259, cell260, cell261, cell262, cell263]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell252_ok
  · exact cell253_ok
  · exact cell254_ok
  · exact cell255_ok
  · exact cell256_ok
  · exact cell257_ok
  · exact cell258_ok
  · exact cell259_ok
  · exact cell260_ok
  · exact cell261_ok
  · exact cell262_ok
  · exact cell263_ok

def part22 : List QuadraticCell := [cell264, cell265, cell266, cell267, cell268, cell269, cell270, cell271, cell272, cell273, cell274, cell275]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell264_ok
  · exact cell265_ok
  · exact cell266_ok
  · exact cell267_ok
  · exact cell268_ok
  · exact cell269_ok
  · exact cell270_ok
  · exact cell271_ok
  · exact cell272_ok
  · exact cell273_ok
  · exact cell274_ok
  · exact cell275_ok

def part23 : List QuadraticCell := [cell276, cell277, cell278, cell279, cell280, cell281, cell282, cell283, cell284, cell285, cell286, cell287]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell276_ok
  · exact cell277_ok
  · exact cell278_ok
  · exact cell279_ok
  · exact cell280_ok
  · exact cell281_ok
  · exact cell282_ok
  · exact cell283_ok
  · exact cell284_ok
  · exact cell285_ok
  · exact cell286_ok
  · exact cell287_ok

def part24 : List QuadraticCell := [cell288, cell289, cell290, cell291, cell292, cell293, cell294, cell295, cell296, cell297, cell298, cell299]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell288_ok
  · exact cell289_ok
  · exact cell290_ok
  · exact cell291_ok
  · exact cell292_ok
  · exact cell293_ok
  · exact cell294_ok
  · exact cell295_ok
  · exact cell296_ok
  · exact cell297_ok
  · exact cell298_ok
  · exact cell299_ok

def part25 : List QuadraticCell := [cell300, cell301, cell302, cell303, cell304, cell305, cell306, cell307, cell308, cell309, cell310, cell311]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell300_ok
  · exact cell301_ok
  · exact cell302_ok
  · exact cell303_ok
  · exact cell304_ok
  · exact cell305_ok
  · exact cell306_ok
  · exact cell307_ok
  · exact cell308_ok
  · exact cell309_ok
  · exact cell310_ok
  · exact cell311_ok

def part26 : List QuadraticCell := [cell312, cell313, cell314, cell315, cell316, cell317, cell318, cell319, cell320, cell321, cell322, cell323]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell312_ok
  · exact cell313_ok
  · exact cell314_ok
  · exact cell315_ok
  · exact cell316_ok
  · exact cell317_ok
  · exact cell318_ok
  · exact cell319_ok
  · exact cell320_ok
  · exact cell321_ok
  · exact cell322_ok
  · exact cell323_ok

def part27 : List QuadraticCell := [cell324, cell325, cell326, cell327, cell328, cell329, cell330, cell331, cell332, cell333, cell334, cell335]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell324_ok
  · exact cell325_ok
  · exact cell326_ok
  · exact cell327_ok
  · exact cell328_ok
  · exact cell329_ok
  · exact cell330_ok
  · exact cell331_ok
  · exact cell332_ok
  · exact cell333_ok
  · exact cell334_ok
  · exact cell335_ok

def part28 : List QuadraticCell := [cell336, cell337, cell338, cell339, cell340, cell341, cell342, cell343, cell344, cell345, cell346, cell347]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell336_ok
  · exact cell337_ok
  · exact cell338_ok
  · exact cell339_ok
  · exact cell340_ok
  · exact cell341_ok
  · exact cell342_ok
  · exact cell343_ok
  · exact cell344_ok
  · exact cell345_ok
  · exact cell346_ok
  · exact cell347_ok

def part29 : List QuadraticCell := [cell348, cell349, cell350, cell351, cell352, cell353, cell354, cell355, cell356, cell357, cell358, cell359]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell348_ok
  · exact cell349_ok
  · exact cell350_ok
  · exact cell351_ok
  · exact cell352_ok
  · exact cell353_ok
  · exact cell354_ok
  · exact cell355_ok
  · exact cell356_ok
  · exact cell357_ok
  · exact cell358_ok
  · exact cell359_ok

def part30 : List QuadraticCell := [cell360, cell361, cell362, cell363, cell364, cell365, cell366, cell367, cell368, cell369, cell370, cell371]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell360_ok
  · exact cell361_ok
  · exact cell362_ok
  · exact cell363_ok
  · exact cell364_ok
  · exact cell365_ok
  · exact cell366_ok
  · exact cell367_ok
  · exact cell368_ok
  · exact cell369_ok
  · exact cell370_ok
  · exact cell371_ok

def part31 : List QuadraticCell := [cell372, cell373, cell374, cell375, cell376, cell377, cell378, cell379, cell380, cell381, cell382, cell383]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell372_ok
  · exact cell373_ok
  · exact cell374_ok
  · exact cell375_ok
  · exact cell376_ok
  · exact cell377_ok
  · exact cell378_ok
  · exact cell379_ok
  · exact cell380_ok
  · exact cell381_ok
  · exact cell382_ok
  · exact cell383_ok

def groups : List (List QuadraticCell) := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, part31]
theorem all_physical (c : QuadraticCell) (h : c ∈ groups.flatten) (θ : Fin 5 → ℝ)
    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by
  apply c.physical_either _ θ hθ
  obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp h
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact part22_ok c hc
  · exact part23_ok c hc
  · exact part24_ok c hc
  · exact part25_ok c hc
  · exact part26_ok c hc
  · exact part27_ok c hc
  · exact part28_ok c hc
  · exact part29_ok c hc
  · exact part30_ok c hc
  · exact part31_ok c hc
run_cmd
  for ax in (← Lean.collectAxioms ``all_physical) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the physical profile batch: {ax}"
end Profiles96_0_384
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles96_0_384.all_physical
