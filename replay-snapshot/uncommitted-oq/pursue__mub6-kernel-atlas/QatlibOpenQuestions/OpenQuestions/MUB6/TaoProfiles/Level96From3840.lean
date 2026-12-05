module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles96_3840_4224

def cell3840 : QuadraticCell :=
  ⟨96, ![5, 11, 12, 42, 45], ![33, 69, 75, 255, 273], 3272493/10^8, 269036820/10^8⟩
theorem cell3840_ok : cell3840.linearCheck = true ∨ cell3840.check = true :=
  Or.inl (by decide +kernel)

def cell3841 : QuadraticCell :=
  ⟨96, ![5, 11, 12, 43, 44], ![33, 69, 75, 261, 267], 3272493/10^8, 268787397/10^8⟩
theorem cell3841_ok : cell3841.linearCheck = true ∨ cell3841.check = true :=
  Or.inl (by decide +kernel)

def cell3842 : QuadraticCell :=
  ⟨96, ![5, 11, 12, 43, 45], ![33, 69, 75, 261, 273], 3272493/10^8, 262672252/10^8⟩
theorem cell3842_ok : cell3842.linearCheck = true ∨ cell3842.check = true :=
  Or.inl (by decide +kernel)

def cell3843 : QuadraticCell :=
  ⟨96, ![5, 11, 13, 42, 44], ![33, 69, 81, 255, 267], 3272493/10^8, 276343212/10^8⟩
theorem cell3843_ok : cell3843.linearCheck = true ∨ cell3843.check = true :=
  Or.inl (by decide +kernel)

def cell3844 : QuadraticCell :=
  ⟨96, ![5, 11, 13, 42, 45], ![33, 69, 81, 255, 273], 3272493/10^8, 270162703/10^8⟩
theorem cell3844_ok : cell3844.linearCheck = true ∨ cell3844.check = true :=
  Or.inl (by decide +kernel)

def cell3845 : QuadraticCell :=
  ⟨96, ![5, 11, 13, 43, 44], ![33, 69, 81, 261, 267], 3272493/10^8, 269932931/10^8⟩
theorem cell3845_ok : cell3845.linearCheck = true ∨ cell3845.check = true :=
  Or.inl (by decide +kernel)

def cell3846 : QuadraticCell :=
  ⟨96, ![5, 11, 13, 43, 45], ![33, 69, 81, 261, 273], 3272493/10^8, 263763177/10^8⟩
theorem cell3846_ok : cell3846.linearCheck = true ∨ cell3846.check = true :=
  Or.inl (by decide +kernel)

def cell3847 : QuadraticCell :=
  ⟨96, ![5, 12, 12, 44, 44], ![33, 75, 75, 267, 267], 3272493/10^8, 264050859/10^8⟩
theorem cell3847_ok : cell3847.linearCheck = true ∨ cell3847.check = true :=
  Or.inl (by decide +kernel)

def cell3848 : QuadraticCell :=
  ⟨96, ![5, 12, 12, 44, 45], ![33, 75, 75, 267, 273], 3272493/10^8, 257896845/10^8⟩
theorem cell3848_ok : cell3848.linearCheck = true ∨ cell3848.check = true :=
  Or.inr (by decide +kernel)

def cell3849 : QuadraticCell :=
  ⟨96, ![5, 12, 12, 46, 47], ![33, 75, 75, 279, 285], 3272493/10^8, 234225483/10^8⟩
theorem cell3849_ok : cell3849.linearCheck = true ∨ cell3849.check = true :=
  Or.inr (by decide +kernel)

def cell3850 : QuadraticCell :=
  ⟨96, ![5, 12, 12, 47, 47], ![33, 75, 75, 285, 285], 3272493/10^8, 228594160/10^8⟩
theorem cell3850_ok : cell3850.linearCheck = true ∨ cell3850.check = true :=
  Or.inr (by decide +kernel)

def cell3851 : QuadraticCell :=
  ⟨96, ![5, 12, 13, 44, 44], ![33, 75, 81, 267, 267], 3272493/10^8, 265306540/10^8⟩
theorem cell3851_ok : cell3851.linearCheck = true ∨ cell3851.check = true :=
  Or.inl (by decide +kernel)

def cell3852 : QuadraticCell :=
  ⟨96, ![5, 12, 13, 44, 45], ![33, 75, 81, 267, 273], 3272493/10^8, 259099720/10^8⟩
theorem cell3852_ok : cell3852.linearCheck = true ∨ cell3852.check = true :=
  Or.inr (by decide +kernel)

def cell3853 : QuadraticCell :=
  ⟨96, ![5, 12, 13, 46, 47], ![33, 75, 81, 279, 285], 3272493/10^8, 235145359/10^8⟩
theorem cell3853_ok : cell3853.linearCheck = true ∨ cell3853.check = true :=
  Or.inr (by decide +kernel)

def cell3854 : QuadraticCell :=
  ⟨96, ![5, 12, 13, 47, 47], ![33, 75, 81, 285, 285], 3272493/10^8, 229423008/10^8⟩
theorem cell3854_ok : cell3854.linearCheck = true ∨ cell3854.check = true :=
  Or.inr (by decide +kernel)

def cell3855 : QuadraticCell :=
  ⟨96, ![5, 13, 13, 44, 44], ![33, 81, 81, 267, 267], 3272493/10^8, 266716904/10^8⟩
theorem cell3855_ok : cell3855.linearCheck = true ∨ cell3855.check = true :=
  Or.inl (by decide +kernel)

def cell3856 : QuadraticCell :=
  ⟨96, ![5, 13, 13, 44, 45], ![33, 81, 81, 267, 273], 3272493/10^8, 260461494/10^8⟩
theorem cell3856_ok : cell3856.linearCheck = true ∨ cell3856.check = true :=
  Or.inr (by decide +kernel)

def cell3857 : QuadraticCell :=
  ⟨96, ![5, 13, 13, 47, 47], ![33, 81, 81, 285, 285], 3272493/10^8, 230434777/10^8⟩
theorem cell3857_ok : cell3857.linearCheck = true ∨ cell3857.check = true :=
  Or.inr (by decide +kernel)

def cell3858 : QuadraticCell :=
  ⟨96, ![5, 14, 14, 44, 44], ![33, 87, 87, 267, 267], 3272493/10^8, 269160681/10^8⟩
theorem cell3858_ok : cell3858.linearCheck = true ∨ cell3858.check = true :=
  Or.inl (by decide +kernel)

def cell3859 : QuadraticCell :=
  ⟨96, ![5, 14, 14, 44, 45], ![33, 87, 87, 267, 273], 3272493/10^8, 262819325/10^8⟩
theorem cell3859_ok : cell3859.linearCheck = true ∨ cell3859.check = true :=
  Or.inl (by decide +kernel)

def cell3860 : QuadraticCell :=
  ⟨96, ![5, 14, 14, 45, 45], ![33, 87, 87, 273, 273], 3272493/10^8, 256488140/10^8⟩
theorem cell3860_ok : cell3860.linearCheck = true ∨ cell3860.check = true :=
  Or.inr (by decide +kernel)

def cell3861 : QuadraticCell :=
  ⟨96, ![5, 14, 14, 47, 47], ![33, 87, 87, 285, 285], 3272493/10^8, 232156472/10^8⟩
theorem cell3861_ok : cell3861.linearCheck = true ∨ cell3861.check = true :=
  Or.inr (by decide +kernel)

def cell3862 : QuadraticCell :=
  ⟨96, ![5, 14, 15, 44, 44], ![33, 87, 93, 267, 267], 3272493/10^8, 270192315/10^8⟩
theorem cell3862_ok : cell3862.linearCheck = true ∨ cell3862.check = true :=
  Or.inl (by decide +kernel)

def cell3863 : QuadraticCell :=
  ⟨96, ![5, 14, 15, 44, 45], ![33, 87, 93, 267, 273], 3272493/10^8, 263813643/10^8⟩
theorem cell3863_ok : cell3863.linearCheck = true ∨ cell3863.check = true :=
  Or.inl (by decide +kernel)

def cell3864 : QuadraticCell :=
  ⟨96, ![5, 14, 15, 45, 45], ![33, 87, 93, 273, 273], 3272493/10^8, 257443261/10^8⟩
theorem cell3864_ok : cell3864.linearCheck = true ∨ cell3864.check = true :=
  Or.inr (by decide +kernel)

def cell3865 : QuadraticCell :=
  ⟨96, ![5, 14, 15, 47, 47], ![33, 87, 93, 285, 285], 3272493/10^8, 232864967/10^8⟩
theorem cell3865_ok : cell3865.linearCheck = true ∨ cell3865.check = true :=
  Or.inr (by decide +kernel)

def cell3866 : QuadraticCell :=
  ⟨96, ![5, 15, 15, 44, 44], ![33, 93, 93, 267, 267], 3272493/10^8, 271377864/10^8⟩
theorem cell3866_ok : cell3866.linearCheck = true ∨ cell3866.check = true :=
  Or.inl (by decide +kernel)

def cell3867 : QuadraticCell :=
  ⟨96, ![5, 15, 15, 44, 45], ![33, 93, 93, 267, 273], 3272493/10^8, 264965889/10^8⟩
theorem cell3867_ok : cell3867.linearCheck = true ∨ cell3867.check = true :=
  Or.inl (by decide +kernel)

def cell3868 : QuadraticCell :=
  ⟨96, ![5, 15, 15, 45, 45], ![33, 93, 93, 273, 273], 3272493/10^8, 258560519/10^8⟩
theorem cell3868_ok : cell3868.linearCheck = true ∨ cell3868.check = true :=
  Or.inr (by decide +kernel)

def cell3869 : QuadraticCell :=
  ⟨96, ![5, 15, 15, 47, 47], ![33, 93, 93, 285, 285], 3272493/10^8, 233754575/10^8⟩
theorem cell3869_ok : cell3869.linearCheck = true ∨ cell3869.check = true :=
  Or.inr (by decide +kernel)

def cell3870 : QuadraticCell :=
  ⟨96, ![5, 52, 52, 84, 84], ![33, 315, 315, 507, 507], 3272493/10^8, 217743561/10^8⟩
theorem cell3870_ok : cell3870.linearCheck = true ∨ cell3870.check = true :=
  Or.inl (by decide +kernel)

def cell3871 : QuadraticCell :=
  ⟨96, ![5, 52, 52, 84, 85], ![33, 315, 315, 507, 513], 3272493/10^8, 217172239/10^8⟩
theorem cell3871_ok : cell3871.linearCheck = true ∨ cell3871.check = true :=
  Or.inl (by decide +kernel)

def cell3872 : QuadraticCell :=
  ⟨96, ![5, 52, 52, 85, 85], ![33, 315, 315, 513, 513], 3272493/10^8, 216797019/10^8⟩
theorem cell3872_ok : cell3872.linearCheck = true ∨ cell3872.check = true :=
  Or.inl (by decide +kernel)

def cell3873 : QuadraticCell :=
  ⟨96, ![5, 52, 53, 84, 84], ![33, 315, 321, 507, 507], 3272493/10^8, 223731437/10^8⟩
theorem cell3873_ok : cell3873.linearCheck = true ∨ cell3873.check = true :=
  Or.inl (by decide +kernel)

def cell3874 : QuadraticCell :=
  ⟨96, ![5, 52, 53, 84, 85], ![33, 315, 321, 507, 513], 3272493/10^8, 223079487/10^8⟩
theorem cell3874_ok : cell3874.linearCheck = true ∨ cell3874.check = true :=
  Or.inl (by decide +kernel)

def cell3875 : QuadraticCell :=
  ⟨96, ![5, 52, 53, 85, 85], ![33, 315, 321, 513, 513], 3272493/10^8, 222618063/10^8⟩
theorem cell3875_ok : cell3875.linearCheck = true ∨ cell3875.check = true :=
  Or.inl (by decide +kernel)

def cell3876 : QuadraticCell :=
  ⟨96, ![5, 53, 53, 84, 84], ![33, 321, 321, 507, 507], 3272493/10^8, 229749639/10^8⟩
theorem cell3876_ok : cell3876.linearCheck = true ∨ cell3876.check = true :=
  Or.inr (by decide +kernel)

def cell3877 : QuadraticCell :=
  ⟨96, ![5, 53, 53, 84, 85], ![33, 321, 321, 507, 513], 3272493/10^8, 229021345/10^8⟩
theorem cell3877_ok : cell3877.linearCheck = true ∨ cell3877.check = true :=
  Or.inr (by decide +kernel)

def cell3878 : QuadraticCell :=
  ⟨96, ![5, 53, 53, 85, 85], ![33, 321, 321, 513, 513], 3272493/10^8, 228478225/10^8⟩
theorem cell3878_ok : cell3878.linearCheck = true ∨ cell3878.check = true :=
  Or.inl (by decide +kernel)

def cell3879 : QuadraticCell :=
  ⟨96, ![5, 55, 57, 86, 88], ![33, 333, 345, 519, 531], 3272493/10^8, 261333273/10^8⟩
theorem cell3879_ok : cell3879.linearCheck = true ∨ cell3879.check = true :=
  Or.inl (by decide +kernel)

def cell3880 : QuadraticCell :=
  ⟨96, ![5, 55, 57, 86, 89], ![33, 333, 345, 519, 537], 3272493/10^8, 259611071/10^8⟩
theorem cell3880_ok : cell3880.linearCheck = true ∨ cell3880.check = true :=
  Or.inr (by decide +kernel)

def cell3881 : QuadraticCell :=
  ⟨96, ![5, 55, 57, 87, 88], ![33, 333, 345, 525, 531], 3272493/10^8, 260451894/10^8⟩
theorem cell3881_ok : cell3881.linearCheck = true ∨ cell3881.check = true :=
  Or.inr (by decide +kernel)

def cell3882 : QuadraticCell :=
  ⟨96, ![5, 55, 57, 87, 89], ![33, 333, 345, 525, 537], 3272493/10^8, 258887868/10^8⟩
theorem cell3882_ok : cell3882.linearCheck = true ∨ cell3882.check = true :=
  Or.inr (by decide +kernel)

def cell3883 : QuadraticCell :=
  ⟨96, ![6, 6, 26, 72, 72], ![39, 39, 159, 435, 435], 3272493/10^8, 273067206/10^8⟩
theorem cell3883_ok : cell3883.linearCheck = true ∨ cell3883.check = true :=
  Or.inl (by decide +kernel)

def cell3884 : QuadraticCell :=
  ⟨96, ![6, 6, 26, 72, 73], ![39, 39, 159, 435, 441], 3272493/10^8, 279553781/10^8⟩
theorem cell3884_ok : cell3884.linearCheck = true ∨ cell3884.check = true :=
  Or.inl (by decide +kernel)

def cell3885 : QuadraticCell :=
  ⟨96, ![6, 6, 26, 73, 73], ![39, 39, 159, 441, 441], 3272493/10^8, 286042963/10^8⟩
theorem cell3885_ok : cell3885.linearCheck = true ∨ cell3885.check = true :=
  Or.inl (by decide +kernel)

def cell3886 : QuadraticCell :=
  ⟨96, ![6, 6, 27, 72, 72], ![39, 39, 165, 435, 435], 3272493/10^8, 266757039/10^8⟩
theorem cell3886_ok : cell3886.linearCheck = true ∨ cell3886.check = true :=
  Or.inl (by decide +kernel)

def cell3887 : QuadraticCell :=
  ⟨96, ![6, 6, 27, 72, 73], ![39, 39, 165, 435, 441], 3272493/10^8, 273238036/10^8⟩
theorem cell3887_ok : cell3887.linearCheck = true ∨ cell3887.check = true :=
  Or.inl (by decide +kernel)

def cell3888 : QuadraticCell :=
  ⟨96, ![6, 6, 27, 73, 73], ![39, 39, 165, 441, 441], 3272493/10^8, 279721959/10^8⟩
theorem cell3888_ok : cell3888.linearCheck = true ∨ cell3888.check = true :=
  Or.inl (by decide +kernel)

def cell3889 : QuadraticCell :=
  ⟨96, ![6, 6, 28, 72, 72], ![39, 39, 171, 435, 435], 3272493/10^8, 260589643/10^8⟩
theorem cell3889_ok : cell3889.linearCheck = true ∨ cell3889.check = true :=
  Or.inr (by decide +kernel)

def cell3890 : QuadraticCell :=
  ⟨96, ![6, 6, 28, 72, 73], ![39, 39, 171, 435, 441], 3272493/10^8, 267063048/10^8⟩
theorem cell3890_ok : cell3890.linearCheck = true ∨ cell3890.check = true :=
  Or.inl (by decide +kernel)

def cell3891 : QuadraticCell :=
  ⟨96, ![6, 6, 28, 73, 73], ![39, 39, 171, 441, 441], 3272493/10^8, 273539803/10^8⟩
theorem cell3891_ok : cell3891.linearCheck = true ∨ cell3891.check = true :=
  Or.inl (by decide +kernel)

def cell3892 : QuadraticCell :=
  ⟨96, ![6, 6, 29, 72, 73], ![39, 39, 177, 435, 441], 3272493/10^8, 261066169/10^8⟩
theorem cell3892_ok : cell3892.linearCheck = true ∨ cell3892.check = true :=
  Or.inr (by decide +kernel)

def cell3893 : QuadraticCell :=
  ⟨96, ![6, 6, 29, 73, 73], ![39, 39, 177, 441, 441], 3272493/10^8, 267533497/10^8⟩
theorem cell3893_ok : cell3893.linearCheck = true ∨ cell3893.check = true :=
  Or.inl (by decide +kernel)

def cell3894 : QuadraticCell :=
  ⟨96, ![6, 6, 40, 40, 88], ![39, 39, 243, 243, 531], 3272493/10^8, 233335961/10^8⟩
theorem cell3894_ok : cell3894.linearCheck = true ∨ cell3894.check = true :=
  Or.inr (by decide +kernel)

def cell3895 : QuadraticCell :=
  ⟨96, ![6, 6, 40, 41, 88], ![39, 39, 243, 249, 531], 3272493/10^8, 227691554/10^8⟩
theorem cell3895_ok : cell3895.linearCheck = true ∨ cell3895.check = true :=
  Or.inl (by decide +kernel)

def cell3896 : QuadraticCell :=
  ⟨96, ![6, 6, 40, 41, 89], ![39, 39, 243, 249, 537], 3272493/10^8, 233335961/10^8⟩
theorem cell3896_ok : cell3896.linearCheck = true ∨ cell3896.check = true :=
  Or.inr (by decide +kernel)

def cell3897 : QuadraticCell :=
  ⟨96, ![6, 6, 41, 41, 88], ![39, 39, 249, 249, 531], 3272493/10^8, 222096511/10^8⟩
theorem cell3897_ok : cell3897.linearCheck = true ∨ cell3897.check = true :=
  Or.inl (by decide +kernel)

def cell3898 : QuadraticCell :=
  ⟨96, ![6, 6, 41, 41, 89], ![39, 39, 249, 249, 537], 3272493/10^8, 227691554/10^8⟩
theorem cell3898_ok : cell3898.linearCheck = true ∨ cell3898.check = true :=
  Or.inl (by decide +kernel)

def cell3899 : QuadraticCell :=
  ⟨96, ![6, 7, 26, 72, 72], ![39, 45, 159, 435, 435], 3272493/10^8, 269837404/10^8⟩
theorem cell3899_ok : cell3899.linearCheck = true ∨ cell3899.check = true :=
  Or.inl (by decide +kernel)

def cell3900 : QuadraticCell :=
  ⟨96, ![6, 7, 26, 72, 73], ![39, 45, 159, 435, 441], 3272493/10^8, 276340492/10^8⟩
theorem cell3900_ok : cell3900.linearCheck = true ∨ cell3900.check = true :=
  Or.inl (by decide +kernel)

def cell3901 : QuadraticCell :=
  ⟨96, ![6, 7, 26, 73, 73], ![39, 45, 159, 441, 441], 3272493/10^8, 282845459/10^8⟩
theorem cell3901_ok : cell3901.linearCheck = true ∨ cell3901.check = true :=
  Or.inl (by decide +kernel)

def cell3902 : QuadraticCell :=
  ⟨96, ![6, 7, 27, 72, 72], ![39, 45, 165, 435, 435], 3272493/10^8, 263491953/10^8⟩
theorem cell3902_ok : cell3902.linearCheck = true ∨ cell3902.check = true :=
  Or.inl (by decide +kernel)

def cell3903 : QuadraticCell :=
  ⟨96, ![6, 7, 27, 72, 73], ![39, 45, 165, 435, 441], 3272493/10^8, 269990633/10^8⟩
theorem cell3903_ok : cell3903.linearCheck = true ∨ cell3903.check = true :=
  Or.inl (by decide +kernel)

def cell3904 : QuadraticCell :=
  ⟨96, ![6, 7, 27, 73, 73], ![39, 45, 165, 441, 441], 3272493/10^8, 276491442/10^8⟩
theorem cell3904_ok : cell3904.linearCheck = true ∨ cell3904.check = true :=
  Or.inl (by decide +kernel)

def cell3905 : QuadraticCell :=
  ⟨96, ![6, 7, 28, 72, 73], ![39, 45, 171, 435, 441], 3272493/10^8, 263771296/10^8⟩
theorem cell3905_ok : cell3905.linearCheck = true ∨ cell3905.check = true :=
  Or.inl (by decide +kernel)

def cell3906 : QuadraticCell :=
  ⟨96, ![6, 7, 28, 73, 73], ![39, 45, 171, 441, 441], 3272493/10^8, 270266304/10^8⟩
theorem cell3906_ok : cell3906.linearCheck = true ∨ cell3906.check = true :=
  Or.inl (by decide +kernel)

def cell3907 : QuadraticCell :=
  ⟨96, ![6, 7, 29, 73, 73], ![39, 45, 177, 441, 441], 3272493/10^8, 264206741/10^8⟩
theorem cell3907_ok : cell3907.linearCheck = true ∨ cell3907.check = true :=
  Or.inl (by decide +kernel)

def cell3908 : QuadraticCell :=
  ⟨96, ![6, 7, 40, 40, 88], ![39, 45, 243, 243, 531], 3272493/10^8, 234281502/10^8⟩
theorem cell3908_ok : cell3908.linearCheck = true ∨ cell3908.check = true :=
  Or.inr (by decide +kernel)

def cell3909 : QuadraticCell :=
  ⟨96, ![6, 7, 40, 41, 88], ![39, 45, 243, 249, 531], 3272493/10^8, 228546405/10^8⟩
theorem cell3909_ok : cell3909.linearCheck = true ∨ cell3909.check = true :=
  Or.inl (by decide +kernel)

def cell3910 : QuadraticCell :=
  ⟨96, ![6, 7, 40, 41, 89], ![39, 45, 243, 249, 537], 3272493/10^8, 234281502/10^8⟩
theorem cell3910_ok : cell3910.linearCheck = true ∨ cell3910.check = true :=
  Or.inr (by decide +kernel)

def cell3911 : QuadraticCell :=
  ⟨96, ![6, 7, 41, 41, 88], ![39, 45, 249, 249, 531], 3272493/10^8, 222855871/10^8⟩
theorem cell3911_ok : cell3911.linearCheck = true ∨ cell3911.check = true :=
  Or.inl (by decide +kernel)

def cell3912 : QuadraticCell :=
  ⟨96, ![6, 7, 41, 41, 89], ![39, 45, 249, 249, 537], 3272493/10^8, 228546405/10^8⟩
theorem cell3912_ok : cell3912.linearCheck = true ∨ cell3912.check = true :=
  Or.inl (by decide +kernel)

def cell3913 : QuadraticCell :=
  ⟨96, ![6, 8, 24, 70, 72], ![39, 51, 147, 423, 435], 3272493/10^8, 266260485/10^8⟩
theorem cell3913_ok : cell3913.linearCheck = true ∨ cell3913.check = true :=
  Or.inl (by decide +kernel)

def cell3914 : QuadraticCell :=
  ⟨96, ![6, 8, 24, 70, 73], ![39, 51, 147, 423, 441], 3272493/10^8, 272780759/10^8⟩
theorem cell3914_ok : cell3914.linearCheck = true ∨ cell3914.check = true :=
  Or.inl (by decide +kernel)

def cell3915 : QuadraticCell :=
  ⟨96, ![6, 8, 24, 71, 72], ![39, 51, 147, 429, 435], 3272493/10^8, 272797832/10^8⟩
theorem cell3915_ok : cell3915.linearCheck = true ∨ cell3915.check = true :=
  Or.inl (by decide +kernel)

def cell3916 : QuadraticCell :=
  ⟨96, ![6, 8, 24, 71, 73], ![39, 51, 147, 429, 441], 3272493/10^8, 279317498/10^8⟩
theorem cell3916_ok : cell3916.linearCheck = true ∨ cell3916.check = true :=
  Or.inl (by decide +kernel)

def cell3917 : QuadraticCell :=
  ⟨96, ![6, 8, 25, 70, 72], ![39, 51, 153, 423, 435], 3272493/10^8, 259741395/10^8⟩
theorem cell3917_ok : cell3917.linearCheck = true ∨ cell3917.check = true :=
  Or.inr (by decide +kernel)

def cell3918 : QuadraticCell :=
  ⟨96, ![6, 8, 25, 70, 73], ![39, 51, 153, 423, 441], 3272493/10^8, 266260485/10^8⟩
theorem cell3918_ok : cell3918.linearCheck = true ∨ cell3918.check = true :=
  Or.inl (by decide +kernel)

def cell3919 : QuadraticCell :=
  ⟨96, ![6, 8, 25, 71, 72], ![39, 51, 153, 429, 435], 3272493/10^8, 266279352/10^8⟩
theorem cell3919_ok : cell3919.linearCheck = true ∨ cell3919.check = true :=
  Or.inl (by decide +kernel)

def cell3920 : QuadraticCell :=
  ⟨96, ![6, 8, 25, 71, 73], ![39, 51, 153, 429, 441], 3272493/10^8, 272797832/10^8⟩
theorem cell3920_ok : cell3920.linearCheck = true ∨ cell3920.check = true :=
  Or.inl (by decide +kernel)

def cell3921 : QuadraticCell :=
  ⟨96, ![6, 9, 24, 70, 72], ![39, 57, 147, 423, 435], 3272493/10^8, 262569337/10^8⟩
theorem cell3921_ok : cell3921.linearCheck = true ∨ cell3921.check = true :=
  Or.inl (by decide +kernel)

def cell3922 : QuadraticCell :=
  ⟨96, ![6, 9, 24, 70, 73], ![39, 57, 147, 423, 441], 3272493/10^8, 269099483/10^8⟩
theorem cell3922_ok : cell3922.linearCheck = true ∨ cell3922.check = true :=
  Or.inl (by decide +kernel)

def cell3923 : QuadraticCell :=
  ⟨96, ![6, 9, 24, 71, 72], ![39, 57, 147, 429, 435], 3272493/10^8, 269099483/10^8⟩
theorem cell3923_ok : cell3923.linearCheck = true ∨ cell3923.check = true :=
  Or.inl (by decide +kernel)

def cell3924 : QuadraticCell :=
  ⟨96, ![6, 9, 24, 71, 73], ![39, 57, 147, 429, 441], 3272493/10^8, 275628949/10^8⟩
theorem cell3924_ok : cell3924.linearCheck = true ∨ cell3924.check = true :=
  Or.inl (by decide +kernel)

def cell3925 : QuadraticCell :=
  ⟨96, ![6, 9, 25, 70, 73], ![39, 57, 153, 423, 441], 3272493/10^8, 262569337/10^8⟩
theorem cell3925_ok : cell3925.linearCheck = true ∨ cell3925.check = true :=
  Or.inl (by decide +kernel)

def cell3926 : QuadraticCell :=
  ⟨96, ![6, 9, 25, 71, 72], ![39, 57, 153, 429, 435], 3272493/10^8, 262570732/10^8⟩
theorem cell3926_ok : cell3926.linearCheck = true ∨ cell3926.check = true :=
  Or.inl (by decide +kernel)

def cell3927 : QuadraticCell :=
  ⟨96, ![6, 9, 25, 71, 73], ![39, 57, 153, 429, 441], 3272493/10^8, 269099483/10^8⟩
theorem cell3927_ok : cell3927.linearCheck = true ∨ cell3927.check = true :=
  Or.inl (by decide +kernel)

def cell3928 : QuadraticCell :=
  ⟨96, ![6, 54, 54, 86, 86], ![39, 327, 327, 519, 519], 3272493/10^8, 233016290/10^8⟩
theorem cell3928_ok : cell3928.linearCheck = true ∨ cell3928.check = true :=
  Or.inr (by decide +kernel)

def cell3929 : QuadraticCell :=
  ⟨96, ![6, 54, 54, 86, 87], ![39, 327, 327, 519, 525], 3272493/10^8, 232097986/10^8⟩
theorem cell3929_ok : cell3929.linearCheck = true ∨ cell3929.check = true :=
  Or.inr (by decide +kernel)

def cell3930 : QuadraticCell :=
  ⟨96, ![6, 54, 54, 87, 87], ![39, 327, 327, 525, 525], 3272493/10^8, 231361193/10^8⟩
theorem cell3930_ok : cell3930.linearCheck = true ∨ cell3930.check = true :=
  Or.inr (by decide +kernel)

def cell3931 : QuadraticCell :=
  ⟨96, ![6, 54, 54, 88, 88], ![39, 327, 327, 531, 531], 3272493/10^8, 229584662/10^8⟩
theorem cell3931_ok : cell3931.linearCheck = true ∨ cell3931.check = true :=
  Or.inr (by decide +kernel)

def cell3932 : QuadraticCell :=
  ⟨96, ![6, 56, 56, 86, 86], ![39, 339, 339, 519, 519], 3272493/10^8, 257857689/10^8⟩
theorem cell3932_ok : cell3932.linearCheck = true ∨ cell3932.check = true :=
  Or.inr (by decide +kernel)

def cell3933 : QuadraticCell :=
  ⟨96, ![6, 56, 56, 86, 87], ![39, 339, 339, 519, 525], 3272493/10^8, 256713985/10^8⟩
theorem cell3933_ok : cell3933.linearCheck = true ∨ cell3933.check = true :=
  Or.inr (by decide +kernel)

def cell3934 : QuadraticCell :=
  ⟨96, ![6, 56, 57, 86, 86], ![39, 339, 345, 519, 519], 3272493/10^8, 264268474/10^8⟩
theorem cell3934_ok : cell3934.linearCheck = true ∨ cell3934.check = true :=
  Or.inl (by decide +kernel)

def cell3935 : QuadraticCell :=
  ⟨96, ![6, 56, 57, 86, 87], ![39, 339, 345, 519, 525], 3272493/10^8, 263090355/10^8⟩
theorem cell3935_ok : cell3935.linearCheck = true ∨ cell3935.check = true :=
  Or.inl (by decide +kernel)

def cell3936 : QuadraticCell :=
  ⟨96, ![6, 56, 57, 87, 87], ![39, 339, 345, 525, 525], 3272493/10^8, 262070385/10^8⟩
theorem cell3936_ok : cell3936.linearCheck = true ∨ cell3936.check = true :=
  Or.inl (by decide +kernel)

def cell3937 : QuadraticCell :=
  ⟨96, ![6, 57, 57, 86, 86], ![39, 345, 345, 519, 519], 3272493/10^8, 270685627/10^8⟩
theorem cell3937_ok : cell3937.linearCheck = true ∨ cell3937.check = true :=
  Or.inl (by decide +kernel)

def cell3938 : QuadraticCell :=
  ⟨96, ![6, 57, 57, 86, 87], ![39, 345, 345, 519, 525], 3272493/10^8, 269474754/10^8⟩
theorem cell3938_ok : cell3938.linearCheck = true ∨ cell3938.check = true :=
  Or.inl (by decide +kernel)

def cell3939 : QuadraticCell :=
  ⟨96, ![6, 57, 57, 87, 87], ![39, 345, 345, 525, 525], 3272493/10^8, 268417996/10^8⟩
theorem cell3939_ok : cell3939.linearCheck = true ∨ cell3939.check = true :=
  Or.inl (by decide +kernel)

def cell3940 : QuadraticCell :=
  ⟨96, ![7, 7, 26, 72, 72], ![45, 45, 159, 435, 435], 3272493/10^8, 266729063/10^8⟩
theorem cell3940_ok : cell3940.linearCheck = true ∨ cell3940.check = true :=
  Or.inl (by decide +kernel)

def cell3941 : QuadraticCell :=
  ⟨96, ![7, 7, 26, 72, 73], ![45, 45, 159, 435, 441], 3272493/10^8, 273246156/10^8⟩
theorem cell3941_ok : cell3941.linearCheck = true ∨ cell3941.check = true :=
  Or.inl (by decide +kernel)

def cell3942 : QuadraticCell :=
  ⟨96, ![7, 7, 26, 73, 73], ![45, 45, 159, 441, 441], 3272493/10^8, 279764497/10^8⟩
theorem cell3942_ok : cell3942.linearCheck = true ∨ cell3942.check = true :=
  Or.inl (by decide +kernel)

def cell3943 : QuadraticCell :=
  ⟨96, ![7, 7, 27, 72, 72], ![45, 45, 165, 435, 435], 3272493/10^8, 260350425/10^8⟩
theorem cell3943_ok : cell3943.linearCheck = true ∨ cell3943.check = true :=
  Or.inr (by decide +kernel)

def cell3944 : QuadraticCell :=
  ⟨96, ![7, 7, 27, 72, 73], ![45, 45, 165, 435, 441], 3272493/10^8, 266864202/10^8⟩
theorem cell3944_ok : cell3944.linearCheck = true ∨ cell3944.check = true :=
  Or.inl (by decide +kernel)

def cell3945 : QuadraticCell :=
  ⟨96, ![7, 7, 27, 73, 73], ![45, 45, 165, 441, 441], 3272493/10^8, 273379413/10^8⟩
theorem cell3945_ok : cell3945.linearCheck = true ∨ cell3945.check = true :=
  Or.inl (by decide +kernel)

def cell3946 : QuadraticCell :=
  ⟨96, ![7, 7, 28, 72, 73], ![45, 45, 171, 435, 441], 3272493/10^8, 260602313/10^8⟩
theorem cell3946_ok : cell3946.linearCheck = true ∨ cell3946.check = true :=
  Or.inr (by decide +kernel)

def cell3947 : QuadraticCell :=
  ⟨96, ![7, 7, 28, 73, 73], ![45, 45, 171, 441, 441], 3272493/10^8, 267113027/10^8⟩
theorem cell3947_ok : cell3947.linearCheck = true ∨ cell3947.check = true :=
  Or.inl (by decide +kernel)

def cell3948 : QuadraticCell :=
  ⟨96, ![7, 7, 29, 73, 73], ![45, 45, 177, 441, 441], 3272493/10^8, 261001676/10^8⟩
theorem cell3948_ok : cell3948.linearCheck = true ∨ cell3948.check = true :=
  Or.inr (by decide +kernel)

def cell3949 : QuadraticCell :=
  ⟨96, ![7, 7, 40, 41, 88], ![45, 45, 243, 249, 531], 3272493/10^8, 229584662/10^8⟩
theorem cell3949_ok : cell3949.linearCheck = true ∨ cell3949.check = true :=
  Or.inr (by decide +kernel)

def cell3950 : QuadraticCell :=
  ⟨96, ![7, 7, 41, 41, 88], ![45, 45, 249, 249, 531], 3272493/10^8, 223804069/10^8⟩
theorem cell3950_ok : cell3950.linearCheck = true ∨ cell3950.check = true :=
  Or.inl (by decide +kernel)

def cell3951 : QuadraticCell :=
  ⟨96, ![7, 8, 24, 70, 72], ![45, 51, 147, 423, 435], 3272493/10^8, 263310978/10^8⟩
theorem cell3951_ok : cell3951.linearCheck = true ∨ cell3951.check = true :=
  Or.inl (by decide +kernel)

def cell3952 : QuadraticCell :=
  ⟨96, ![7, 8, 24, 70, 73], ![45, 51, 147, 423, 441], 3272493/10^8, 269841794/10^8⟩
theorem cell3952_ok : cell3952.linearCheck = true ∨ cell3952.check = true :=
  Or.inl (by decide +kernel)

def cell3953 : QuadraticCell :=
  ⟨96, ![7, 8, 24, 71, 72], ![45, 51, 147, 429, 435], 3272493/10^8, 269840437/10^8⟩
theorem cell3953_ok : cell3953.linearCheck = true ∨ cell3953.check = true :=
  Or.inl (by decide +kernel)

def cell3954 : QuadraticCell :=
  ⟨96, ![7, 8, 24, 71, 73], ![45, 51, 147, 429, 441], 3272493/10^8, 276370574/10^8⟩
theorem cell3954_ok : cell3954.linearCheck = true ∨ cell3954.check = true :=
  Or.inl (by decide +kernel)

def cell3955 : QuadraticCell :=
  ⟨96, ![7, 8, 25, 70, 73], ![45, 51, 153, 423, 441], 3272493/10^8, 263310978/10^8⟩
theorem cell3955_ok : cell3955.linearCheck = true ∨ cell3955.check = true :=
  Or.inl (by decide +kernel)

def cell3956 : QuadraticCell :=
  ⟨96, ![7, 8, 25, 71, 72], ![45, 51, 153, 429, 435], 3272493/10^8, 263310978/10^8⟩
theorem cell3956_ok : cell3956.linearCheck = true ∨ cell3956.check = true :=
  Or.inl (by decide +kernel)

def cell3957 : QuadraticCell :=
  ⟨96, ![7, 8, 25, 71, 73], ![45, 51, 153, 429, 441], 3272493/10^8, 269840437/10^8⟩
theorem cell3957_ok : cell3957.linearCheck = true ∨ cell3957.check = true :=
  Or.inl (by decide +kernel)

def cell3958 : QuadraticCell :=
  ⟨96, ![7, 9, 24, 70, 72], ![45, 57, 147, 423, 435], 3272493/10^8, 259741395/10^8⟩
theorem cell3958_ok : cell3958.linearCheck = true ∨ cell3958.check = true :=
  Or.inr (by decide +kernel)

def cell3959 : QuadraticCell :=
  ⟨96, ![7, 9, 24, 70, 73], ![45, 57, 147, 423, 441], 3272493/10^8, 266279352/10^8⟩
theorem cell3959_ok : cell3959.linearCheck = true ∨ cell3959.check = true :=
  Or.inl (by decide +kernel)

def cell3960 : QuadraticCell :=
  ⟨96, ![7, 9, 24, 71, 72], ![45, 57, 147, 429, 435], 3272493/10^8, 266260485/10^8⟩
theorem cell3960_ok : cell3960.linearCheck = true ∨ cell3960.check = true :=
  Or.inl (by decide +kernel)

def cell3961 : QuadraticCell :=
  ⟨96, ![7, 9, 24, 71, 73], ![45, 57, 147, 429, 441], 3272493/10^8, 272797832/10^8⟩
theorem cell3961_ok : cell3961.linearCheck = true ∨ cell3961.check = true :=
  Or.inl (by decide +kernel)

def cell3962 : QuadraticCell :=
  ⟨96, ![7, 9, 25, 70, 73], ![45, 57, 153, 423, 441], 3272493/10^8, 259741395/10^8⟩
theorem cell3962_ok : cell3962.linearCheck = true ∨ cell3962.check = true :=
  Or.inr (by decide +kernel)

def cell3963 : QuadraticCell :=
  ⟨96, ![7, 9, 25, 71, 72], ![45, 57, 153, 429, 435], 3272493/10^8, 259723464/10^8⟩
theorem cell3963_ok : cell3963.linearCheck = true ∨ cell3963.check = true :=
  Or.inr (by decide +kernel)

def cell3964 : QuadraticCell :=
  ⟨96, ![7, 9, 25, 71, 73], ![45, 57, 153, 429, 441], 3272493/10^8, 266260485/10^8⟩
theorem cell3964_ok : cell3964.linearCheck = true ∨ cell3964.check = true :=
  Or.inl (by decide +kernel)

def cell3965 : QuadraticCell :=
  ⟨96, ![7, 54, 54, 86, 86], ![45, 327, 327, 519, 519], 3272493/10^8, 226924945/10^8⟩
theorem cell3965_ok : cell3965.linearCheck = true ∨ cell3965.check = true :=
  Or.inl (by decide +kernel)

def cell3966 : QuadraticCell :=
  ⟨96, ![7, 54, 54, 86, 87], ![45, 327, 327, 519, 525], 3272493/10^8, 226076615/10^8⟩
theorem cell3966_ok : cell3966.linearCheck = true ∨ cell3966.check = true :=
  Or.inl (by decide +kernel)

def cell3967 : QuadraticCell :=
  ⟨96, ![7, 54, 54, 87, 87], ![45, 327, 327, 525, 525], 3272493/10^8, 225415137/10^8⟩
theorem cell3967_ok : cell3967.linearCheck = true ∨ cell3967.check = true :=
  Or.inl (by decide +kernel)

def cell3968 : QuadraticCell :=
  ⟨96, ![7, 54, 55, 86, 86], ![45, 327, 333, 519, 519], 3272493/10^8, 233016290/10^8⟩
theorem cell3968_ok : cell3968.linearCheck = true ∨ cell3968.check = true :=
  Or.inr (by decide +kernel)

def cell3969 : QuadraticCell :=
  ⟨96, ![7, 54, 55, 86, 87], ![45, 327, 333, 519, 525], 3272493/10^8, 232097986/10^8⟩
theorem cell3969_ok : cell3969.linearCheck = true ∨ cell3969.check = true :=
  Or.inr (by decide +kernel)

def cell3970 : QuadraticCell :=
  ⟨96, ![7, 54, 55, 87, 87], ![45, 327, 333, 525, 525], 3272493/10^8, 231361193/10^8⟩
theorem cell3970_ok : cell3970.linearCheck = true ∨ cell3970.check = true :=
  Or.inr (by decide +kernel)

def cell3971 : QuadraticCell :=
  ⟨96, ![7, 56, 57, 86, 86], ![45, 339, 345, 519, 519], 3272493/10^8, 258087291/10^8⟩
theorem cell3971_ok : cell3971.linearCheck = true ∨ cell3971.check = true :=
  Or.inr (by decide +kernel)

def cell3972 : QuadraticCell :=
  ⟨96, ![7, 56, 57, 86, 87], ![45, 339, 345, 519, 525], 3272493/10^8, 256964161/10^8⟩
theorem cell3972_ok : cell3972.linearCheck = true ∨ cell3972.check = true :=
  Or.inr (by decide +kernel)

def cell3973 : QuadraticCell :=
  ⟨96, ![7, 57, 57, 86, 86], ![45, 345, 345, 519, 519], 3272493/10^8, 264493897/10^8⟩
theorem cell3973_ok : cell3973.linearCheck = true ∨ cell3973.check = true :=
  Or.inl (by decide +kernel)

def cell3974 : QuadraticCell :=
  ⟨96, ![7, 57, 57, 86, 87], ![45, 345, 345, 519, 525], 3272493/10^8, 263335865/10^8⟩
theorem cell3974_ok : cell3974.linearCheck = true ∨ cell3974.check = true :=
  Or.inl (by decide +kernel)

def cell3975 : QuadraticCell :=
  ⟨96, ![7, 57, 57, 87, 87], ![45, 345, 345, 525, 525], 3272493/10^8, 262335999/10^8⟩
theorem cell3975_ok : cell3975.linearCheck = true ∨ cell3975.check = true :=
  Or.inl (by decide +kernel)

def cell3976 : QuadraticCell :=
  ⟨96, ![8, 8, 24, 72, 72], ![51, 51, 147, 435, 435], 3272493/10^8, 273171135/10^8⟩
theorem cell3976_ok : cell3976.linearCheck = true ∨ cell3976.check = true :=
  Or.inl (by decide +kernel)

def cell3977 : QuadraticCell :=
  ⟨96, ![8, 8, 24, 72, 73], ![51, 51, 147, 435, 441], 3272493/10^8, 279708567/10^8⟩
theorem cell3977_ok : cell3977.linearCheck = true ∨ cell3977.check = true :=
  Or.inl (by decide +kernel)

def cell3978 : QuadraticCell :=
  ⟨96, ![8, 8, 24, 73, 73], ![51, 51, 147, 441, 441], 3272493/10^8, 286246291/10^8⟩
theorem cell3978_ok : cell3978.linearCheck = true ∨ cell3978.check = true :=
  Or.inl (by decide +kernel)

def cell3979 : QuadraticCell :=
  ⟨96, ![8, 8, 25, 72, 72], ![51, 51, 153, 435, 435], 3272493/10^8, 266634016/10^8⟩
theorem cell3979_ok : cell3979.linearCheck = true ∨ cell3979.check = true :=
  Or.inl (by decide +kernel)

def cell3980 : QuadraticCell :=
  ⟨96, ![8, 8, 25, 72, 73], ![51, 51, 153, 435, 441], 3272493/10^8, 273171135/10^8⟩
theorem cell3980_ok : cell3980.linearCheck = true ∨ cell3980.check = true :=
  Or.inl (by decide +kernel)

def cell3981 : QuadraticCell :=
  ⟨96, ![8, 8, 25, 73, 73], ![51, 51, 153, 441, 441], 3272493/10^8, 279708567/10^8⟩
theorem cell3981_ok : cell3981.linearCheck = true ∨ cell3981.check = true :=
  Or.inl (by decide +kernel)

def cell3982 : QuadraticCell :=
  ⟨96, ![8, 8, 26, 72, 72], ![51, 51, 159, 435, 435], 3272493/10^8, 260131667/10^8⟩
theorem cell3982_ok : cell3982.linearCheck = true ∨ cell3982.check = true :=
  Or.inr (by decide +kernel)

def cell3983 : QuadraticCell :=
  ⟨96, ![8, 8, 26, 72, 73], ![51, 51, 159, 435, 441], 3272493/10^8, 266667949/10^8⟩
theorem cell3983_ok : cell3983.linearCheck = true ∨ cell3983.check = true :=
  Or.inl (by decide +kernel)

def cell3984 : QuadraticCell :=
  ⟨96, ![8, 8, 26, 73, 73], ![51, 51, 159, 441, 441], 3272493/10^8, 273204591/10^8⟩
theorem cell3984_ok : cell3984.linearCheck = true ∨ cell3984.check = true :=
  Or.inl (by decide +kernel)

def cell3985 : QuadraticCell :=
  ⟨96, ![8, 8, 27, 70, 70], ![51, 51, 165, 423, 423], 3272493/10^8, 227563916/10^8⟩
theorem cell3985_ok : cell3985.linearCheck = true ∨ cell3985.check = true :=
  Or.inl (by decide +kernel)

def cell3986 : QuadraticCell :=
  ⟨96, ![8, 8, 27, 72, 73], ![51, 51, 165, 435, 441], 3272493/10^8, 260230462/10^8⟩
theorem cell3986_ok : cell3986.linearCheck = true ∨ cell3986.check = true :=
  Or.inr (by decide +kernel)

def cell3987 : QuadraticCell :=
  ⟨96, ![8, 8, 27, 73, 73], ![51, 51, 165, 441, 441], 3272493/10^8, 266765696/10^8⟩
theorem cell3987_ok : cell3987.linearCheck = true ∨ cell3987.check = true :=
  Or.inl (by decide +kernel)

def cell3988 : QuadraticCell :=
  ⟨96, ![8, 8, 28, 70, 70], ![51, 51, 171, 423, 423], 3272493/10^8, 221220194/10^8⟩
theorem cell3988_ok : cell3988.linearCheck = true ∨ cell3988.check = true :=
  Or.inl (by decide +kernel)

def cell3989 : QuadraticCell :=
  ⟨96, ![8, 8, 28, 70, 71], ![51, 51, 171, 423, 429], 3272493/10^8, 227745801/10^8⟩
theorem cell3989_ok : cell3989.linearCheck = true ∨ cell3989.check = true :=
  Or.inl (by decide +kernel)

def cell3990 : QuadraticCell :=
  ⟨96, ![8, 8, 28, 73, 73], ![51, 51, 171, 441, 441], 3272493/10^8, 260425296/10^8⟩
theorem cell3990_ok : cell3990.linearCheck = true ∨ cell3990.check = true :=
  Or.inr (by decide +kernel)

def cell3991 : QuadraticCell :=
  ⟨96, ![8, 8, 28, 74, 74], ![51, 51, 171, 447, 447], 3272493/10^8, 273420016/10^8⟩
theorem cell3991_ok : cell3991.linearCheck = true ∨ cell3991.check = true :=
  Or.inl (by decide +kernel)

def cell3992 : QuadraticCell :=
  ⟨96, ![8, 8, 28, 74, 75], ![51, 51, 171, 447, 453], 3272493/10^8, 279858494/10^8⟩
theorem cell3992_ok : cell3992.linearCheck = true ∨ cell3992.check = true :=
  Or.inl (by decide +kernel)

def cell3993 : QuadraticCell :=
  ⟨96, ![8, 8, 28, 75, 75], ![51, 51, 171, 453, 453], 3272493/10^8, 286301749/10^8⟩
theorem cell3993_ok : cell3993.linearCheck = true ∨ cell3993.check = true :=
  Or.inl (by decide +kernel)

def cell3994 : QuadraticCell :=
  ⟨96, ![8, 8, 29, 70, 70], ![51, 51, 177, 423, 423], 3272493/10^8, 215012069/10^8⟩
theorem cell3994_ok : cell3994.linearCheck = true ∨ cell3994.check = true :=
  Or.inl (by decide +kernel)

def cell3995 : QuadraticCell :=
  ⟨96, ![8, 8, 29, 70, 71], ![51, 51, 177, 423, 429], 3272493/10^8, 221541963/10^8⟩
theorem cell3995_ok : cell3995.linearCheck = true ∨ cell3995.check = true :=
  Or.inl (by decide +kernel)

def cell3996 : QuadraticCell :=
  ⟨96, ![8, 8, 29, 71, 71], ![51, 51, 177, 429, 429], 3272493/10^8, 228072655/10^8⟩
theorem cell3996_ok : cell3996.linearCheck = true ∨ cell3996.check = true :=
  Or.inl (by decide +kernel)

def cell3997 : QuadraticCell :=
  ⟨96, ![8, 8, 29, 74, 74], ![51, 51, 177, 447, 447], 3272493/10^8, 267201108/10^8⟩
theorem cell3997_ok : cell3997.linearCheck = true ∨ cell3997.check = true :=
  Or.inl (by decide +kernel)

def cell3998 : QuadraticCell :=
  ⟨96, ![8, 8, 29, 74, 75], ![51, 51, 177, 447, 453], 3272493/10^8, 273630761/10^8⟩
theorem cell3998_ok : cell3998.linearCheck = true ∨ cell3998.check = true :=
  Or.inl (by decide +kernel)

def cell3999 : QuadraticCell :=
  ⟨96, ![8, 8, 29, 75, 75], ![51, 51, 177, 453, 453], 3272493/10^8, 280065702/10^8⟩
theorem cell3999_ok : cell3999.linearCheck = true ∨ cell3999.check = true :=
  Or.inl (by decide +kernel)

def cell4000 : QuadraticCell :=
  ⟨96, ![8, 8, 30, 74, 74], ![51, 51, 183, 447, 447], 3272493/10^8, 261149584/10^8⟩
theorem cell4000_ok : cell4000.linearCheck = true ∨ cell4000.check = true :=
  Or.inr (by decide +kernel)

def cell4001 : QuadraticCell :=
  ⟨96, ![8, 8, 30, 74, 75], ![51, 51, 183, 447, 453], 3272493/10^8, 267567691/10^8⟩
theorem cell4001_ok : cell4001.linearCheck = true ∨ cell4001.check = true :=
  Or.inl (by decide +kernel)

def cell4002 : QuadraticCell :=
  ⟨96, ![8, 8, 30, 75, 75], ![51, 51, 183, 453, 453], 3272493/10^8, 273991745/10^8⟩
theorem cell4002_ok : cell4002.linearCheck = true ∨ cell4002.check = true :=
  Or.inl (by decide +kernel)

def cell4003 : QuadraticCell :=
  ⟨96, ![8, 8, 31, 72, 72], ![51, 51, 189, 435, 435], 3272493/10^8, 229325382/10^8⟩
theorem cell4003_ok : cell4003.linearCheck = true ∨ cell4003.check = true :=
  Or.inr (by decide +kernel)

def cell4004 : QuadraticCell :=
  ⟨96, ![8, 8, 31, 74, 75], ![51, 51, 189, 447, 453], 3272493/10^8, 261707576/10^8⟩
theorem cell4004_ok : cell4004.linearCheck = true ∨ cell4004.check = true :=
  Or.inl (by decide +kernel)

def cell4005 : QuadraticCell :=
  ⟨96, ![8, 8, 31, 75, 75], ![51, 51, 189, 453, 453], 3272493/10^8, 268117768/10^8⟩
theorem cell4005_ok : cell4005.linearCheck = true ∨ cell4005.check = true :=
  Or.inl (by decide +kernel)

def cell4006 : QuadraticCell :=
  ⟨96, ![8, 9, 24, 72, 72], ![51, 57, 147, 435, 435], 3272493/10^8, 269705641/10^8⟩
theorem cell4006_ok : cell4006.linearCheck = true ∨ cell4006.check = true :=
  Or.inl (by decide +kernel)

def cell4007 : QuadraticCell :=
  ⟨96, ![8, 9, 24, 72, 73], ![51, 57, 147, 435, 441], 3272493/10^8, 276247579/10^8⟩
theorem cell4007_ok : cell4007.linearCheck = true ∨ cell4007.check = true :=
  Or.inl (by decide +kernel)

def cell4008 : QuadraticCell :=
  ⟨96, ![8, 9, 24, 73, 73], ![51, 57, 147, 441, 441], 3272493/10^8, 282789604/10^8⟩
theorem cell4008_ok : cell4008.linearCheck = true ∨ cell4008.check = true :=
  Or.inl (by decide +kernel)

def cell4009 : QuadraticCell :=
  ⟨96, ![8, 9, 25, 72, 72], ![51, 57, 153, 435, 435], 3272493/10^8, 263163796/10^8⟩
theorem cell4009_ok : cell4009.linearCheck = true ∨ cell4009.check = true :=
  Or.inl (by decide +kernel)

def cell4010 : QuadraticCell :=
  ⟨96, ![8, 9, 25, 72, 73], ![51, 57, 153, 435, 441], 3272493/10^8, 269705641/10^8⟩
theorem cell4010_ok : cell4010.linearCheck = true ∨ cell4010.check = true :=
  Or.inl (by decide +kernel)

def cell4011 : QuadraticCell :=
  ⟨96, ![8, 9, 25, 73, 73], ![51, 57, 153, 441, 441], 3272493/10^8, 276247579/10^8⟩
theorem cell4011_ok : cell4011.linearCheck = true ∨ cell4011.check = true :=
  Or.inl (by decide +kernel)

def cell4012 : QuadraticCell :=
  ⟨96, ![8, 9, 26, 70, 70], ![51, 57, 159, 423, 423], 3272493/10^8, 230559494/10^8⟩
theorem cell4012_ok : cell4012.linearCheck = true ∨ cell4012.check = true :=
  Or.inr (by decide +kernel)

def cell4013 : QuadraticCell :=
  ⟨96, ![8, 9, 26, 72, 73], ![51, 57, 159, 435, 441], 3272493/10^8, 263188787/10^8⟩
theorem cell4013_ok : cell4013.linearCheck = true ∨ cell4013.check = true :=
  Or.inl (by decide +kernel)

def cell4014 : QuadraticCell :=
  ⟨96, ![8, 9, 26, 73, 73], ![51, 57, 159, 441, 441], 3272493/10^8, 269730365/10^8⟩
theorem cell4014_ok : cell4014.linearCheck = true ∨ cell4014.check = true :=
  Or.inl (by decide +kernel)

def cell4015 : QuadraticCell :=
  ⟨96, ![8, 9, 27, 70, 70], ![51, 57, 165, 423, 423], 3272493/10^8, 224091294/10^8⟩
theorem cell4015_ok : cell4015.linearCheck = true ∨ cell4015.check = true :=
  Or.inl (by decide +kernel)

def cell4016 : QuadraticCell :=
  ⟨96, ![8, 9, 27, 70, 71], ![51, 57, 165, 423, 429], 3272493/10^8, 230598451/10^8⟩
theorem cell4016_ok : cell4016.linearCheck = true ∨ cell4016.check = true :=
  Or.inr (by decide +kernel)

def cell4017 : QuadraticCell :=
  ⟨96, ![8, 9, 27, 73, 73], ![51, 57, 165, 441, 441], 3272493/10^8, 263268745/10^8⟩
theorem cell4017_ok : cell4017.linearCheck = true ∨ cell4017.check = true :=
  Or.inl (by decide +kernel)

def cell4018 : QuadraticCell :=
  ⟨96, ![8, 9, 28, 70, 70], ![51, 57, 171, 423, 423], 3272493/10^8, 217709613/10^8⟩
theorem cell4018_ok : cell4018.linearCheck = true ∨ cell4018.check = true :=
  Or.inl (by decide +kernel)

def cell4019 : QuadraticCell :=
  ⟨96, ![8, 9, 28, 70, 71], ![51, 57, 171, 423, 429], 3272493/10^8, 224221130/10^8⟩
theorem cell4019_ok : cell4019.linearCheck = true ∨ cell4019.check = true :=
  Or.inl (by decide +kernel)

def cell4020 : QuadraticCell :=
  ⟨96, ![8, 9, 28, 71, 71], ![51, 57, 171, 429, 429], 3272493/10^8, 230734474/10^8⟩
theorem cell4020_ok : cell4020.linearCheck = true ∨ cell4020.check = true :=
  Or.inr (by decide +kernel)

def cell4021 : QuadraticCell :=
  ⟨96, ![8, 9, 28, 74, 74], ![51, 57, 171, 447, 447], 3272493/10^8, 269919935/10^8⟩
theorem cell4021_ok : cell4021.linearCheck = true ∨ cell4021.check = true :=
  Or.inl (by decide +kernel)

def cell4022 : QuadraticCell :=
  ⟨96, ![8, 9, 28, 74, 75], ![51, 57, 171, 447, 453], 3272493/10^8, 276380660/10^8⟩
theorem cell4022_ok : cell4022.linearCheck = true ∨ cell4022.check = true :=
  Or.inl (by decide +kernel)

def cell4023 : QuadraticCell :=
  ⟨96, ![8, 9, 28, 75, 75], ![51, 57, 171, 453, 453], 3272493/10^8, 282845204/10^8⟩
theorem cell4023_ok : cell4023.linearCheck = true ∨ cell4023.check = true :=
  Or.inl (by decide +kernel)

def cell4024 : QuadraticCell :=
  ⟨96, ![8, 9, 29, 70, 70], ![51, 57, 177, 423, 423], 3272493/10^8, 211450838/10^8⟩
theorem cell4024_ok : cell4024.linearCheck = true ∨ cell4024.check = true :=
  Or.inl (by decide +kernel)

def cell4025 : QuadraticCell :=
  ⟨96, ![8, 9, 29, 70, 71], ![51, 57, 177, 423, 429], 3272493/10^8, 217967825/10^8⟩
theorem cell4025_ok : cell4025.linearCheck = true ∨ cell4025.check = true :=
  Or.inl (by decide +kernel)

def cell4026 : QuadraticCell :=
  ⟨96, ![8, 9, 29, 71, 71], ![51, 57, 177, 429, 429], 3272493/10^8, 224486372/10^8⟩
theorem cell4026_ok : cell4026.linearCheck = true ∨ cell4026.check = true :=
  Or.inl (by decide +kernel)

def cell4027 : QuadraticCell :=
  ⟨96, ![8, 9, 29, 74, 74], ![51, 57, 177, 447, 447], 3272493/10^8, 263660510/10^8⟩
theorem cell4027_ok : cell4027.linearCheck = true ∨ cell4027.check = true :=
  Or.inl (by decide +kernel)

def cell4028 : QuadraticCell :=
  ⟨96, ![8, 9, 29, 74, 75], ![51, 57, 177, 447, 453], 3272493/10^8, 270113775/10^8⟩
theorem cell4028_ok : cell4028.linearCheck = true ∨ cell4028.check = true :=
  Or.inl (by decide +kernel)

def cell4029 : QuadraticCell :=
  ⟨96, ![8, 9, 29, 75, 75], ![51, 57, 177, 453, 453], 3272493/10^8, 276571296/10^8⟩
theorem cell4029_ok : cell4029.linearCheck = true ∨ cell4029.check = true :=
  Or.inl (by decide +kernel)

def cell4030 : QuadraticCell :=
  ⟨96, ![8, 9, 30, 74, 75], ![51, 57, 183, 447, 453], 3272493/10^8, 264001583/10^8⟩
theorem cell4030_ok : cell4030.linearCheck = true ∨ cell4030.check = true :=
  Or.inl (by decide +kernel)

def cell4031 : QuadraticCell :=
  ⟨96, ![8, 9, 30, 75, 75], ![51, 57, 183, 453, 453], 3272493/10^8, 270449752/10^8⟩
theorem cell4031_ok : cell4031.linearCheck = true ∨ cell4031.check = true :=
  Or.inl (by decide +kernel)

def cell4032 : QuadraticCell :=
  ⟨96, ![8, 9, 31, 72, 72], ![51, 57, 189, 435, 435], 3272493/10^8, 225609954/10^8⟩
theorem cell4032_ok : cell4032.linearCheck = true ∨ cell4032.check = true :=
  Or.inl (by decide +kernel)

def cell4033 : QuadraticCell :=
  ⟨96, ![8, 9, 31, 75, 75], ![51, 57, 189, 453, 453], 3272493/10^8, 264518257/10^8⟩
theorem cell4033_ok : cell4033.linearCheck = true ∨ cell4033.check = true :=
  Or.inl (by decide +kernel)

def cell4034 : QuadraticCell :=
  ⟨96, ![8, 10, 28, 72, 75], ![51, 63, 171, 435, 453], 3272493/10^8, 259583573/10^8⟩
theorem cell4034_ok : cell4034.linearCheck = true ∨ cell4034.check = true :=
  Or.inr (by decide +kernel)

def cell4035 : QuadraticCell :=
  ⟨96, ![8, 10, 28, 73, 74], ![51, 63, 171, 441, 447], 3272493/10^8, 259648775/10^8⟩
theorem cell4035_ok : cell4035.linearCheck = true ∨ cell4035.check = true :=
  Or.inr (by decide +kernel)

def cell4036 : QuadraticCell :=
  ⟨96, ![8, 10, 28, 73, 75], ![51, 63, 171, 441, 453], 3272493/10^8, 266127122/10^8⟩
theorem cell4036_ok : cell4036.linearCheck = true ∨ cell4036.check = true :=
  Or.inl (by decide +kernel)

def cell4037 : QuadraticCell :=
  ⟨96, ![8, 10, 28, 74, 74], ![51, 63, 171, 447, 447], 3272493/10^8, 266173238/10^8⟩
theorem cell4037_ok : cell4037.linearCheck = true ∨ cell4037.check = true :=
  Or.inl (by decide +kernel)

def cell4038 : QuadraticCell :=
  ⟨96, ![8, 10, 28, 74, 75], ![51, 63, 171, 447, 453], 3272493/10^8, 272653280/10^8⟩
theorem cell4038_ok : cell4038.linearCheck = true ∨ cell4038.check = true :=
  Or.inl (by decide +kernel)

def cell4039 : QuadraticCell :=
  ⟨96, ![8, 10, 28, 75, 75], ![51, 63, 171, 453, 453], 3272493/10^8, 279136298/10^8⟩
theorem cell4039_ok : cell4039.linearCheck = true ∨ cell4039.check = true :=
  Or.inl (by decide +kernel)

def cell4040 : QuadraticCell :=
  ⟨96, ![8, 10, 29, 73, 75], ![51, 63, 177, 441, 453], 3272493/10^8, 259827547/10^8⟩
theorem cell4040_ok : cell4040.linearCheck = true ∨ cell4040.check = true :=
  Or.inr (by decide +kernel)

def cell4041 : QuadraticCell :=
  ⟨96, ![8, 10, 29, 74, 74], ![51, 63, 177, 447, 447], 3272493/10^8, 259876537/10^8⟩
theorem cell4041_ok : cell4041.linearCheck = true ∨ cell4041.check = true :=
  Or.inr (by decide +kernel)

def cell4042 : QuadraticCell :=
  ⟨96, ![8, 10, 29, 74, 75], ![51, 63, 177, 447, 453], 3272493/10^8, 266350376/10^8⟩
theorem cell4042_ok : cell4042.linearCheck = true ∨ cell4042.check = true :=
  Or.inl (by decide +kernel)

def cell4043 : QuadraticCell :=
  ⟨96, ![8, 10, 29, 75, 75], ![51, 63, 177, 453, 453], 3272493/10^8, 272827554/10^8⟩
theorem cell4043_ok : cell4043.linearCheck = true ∨ cell4043.check = true :=
  Or.inl (by decide +kernel)

def cell4044 : QuadraticCell :=
  ⟨96, ![8, 10, 30, 74, 75], ![51, 63, 183, 447, 453], 3272493/10^8, 260192377/10^8⟩
theorem cell4044_ok : cell4044.linearCheck = true ∨ cell4044.check = true :=
  Or.inr (by decide +kernel)

def cell4045 : QuadraticCell :=
  ⟨96, ![8, 10, 30, 74, 76], ![51, 63, 183, 447, 459], 3272493/10^8, 266584475/10^8⟩
theorem cell4045_ok : cell4045.linearCheck = true ∨ cell4045.check = true :=
  Or.inl (by decide +kernel)

def cell4046 : QuadraticCell :=
  ⟨96, ![8, 10, 30, 74, 77], ![51, 63, 183, 447, 465], 3272493/10^8, 272881972/10^8⟩
theorem cell4046_ok : cell4046.linearCheck = true ∨ cell4046.check = true :=
  Or.inl (by decide +kernel)

def cell4047 : QuadraticCell :=
  ⟨96, ![8, 10, 30, 75, 75], ![51, 63, 183, 453, 453], 3272493/10^8, 266661634/10^8⟩
theorem cell4047_ok : cell4047.linearCheck = true ∨ cell4047.check = true :=
  Or.inl (by decide +kernel)

def cell4048 : QuadraticCell :=
  ⟨96, ![8, 10, 30, 75, 76], ![51, 63, 183, 453, 459], 3272493/10^8, 273058777/10^8⟩
theorem cell4048_ok : cell4048.linearCheck = true ∨ cell4048.check = true :=
  Or.inl (by decide +kernel)

def cell4049 : QuadraticCell :=
  ⟨96, ![8, 10, 30, 75, 77], ![51, 63, 183, 453, 465], 3272493/10^8, 279362300/10^8⟩
theorem cell4049_ok : cell4049.linearCheck = true ∨ cell4049.check = true :=
  Or.inl (by decide +kernel)

def cell4050 : QuadraticCell :=
  ⟨96, ![8, 10, 31, 74, 76], ![51, 63, 189, 447, 459], 3272493/10^8, 260594624/10^8⟩
theorem cell4050_ok : cell4050.linearCheck = true ∨ cell4050.check = true :=
  Or.inr (by decide +kernel)

def cell4051 : QuadraticCell :=
  ⟨96, ![8, 10, 31, 74, 77], ![51, 63, 189, 447, 465], 3272493/10^8, 266874382/10^8⟩
theorem cell4051_ok : cell4051.linearCheck = true ∨ cell4051.check = true :=
  Or.inl (by decide +kernel)

def cell4052 : QuadraticCell :=
  ⟨96, ![8, 10, 31, 75, 75], ![51, 63, 189, 453, 453], 3272493/10^8, 260675996/10^8⟩
theorem cell4052_ok : cell4052.linearCheck = true ∨ cell4052.check = true :=
  Or.inr (by decide +kernel)

def cell4053 : QuadraticCell :=
  ⟨96, ![8, 10, 31, 75, 76], ![51, 63, 189, 453, 459], 3272493/10^8, 267059256/10^8⟩
theorem cell4053_ok : cell4053.linearCheck = true ∨ cell4053.check = true :=
  Or.inl (by decide +kernel)

def cell4054 : QuadraticCell :=
  ⟨96, ![8, 10, 31, 75, 77], ![51, 63, 189, 453, 465], 3272493/10^8, 273345815/10^8⟩
theorem cell4054_ok : cell4054.linearCheck = true ∨ cell4054.check = true :=
  Or.inl (by decide +kernel)

def cell4055 : QuadraticCell :=
  ⟨96, ![8, 11, 28, 73, 75], ![51, 69, 171, 441, 453], 3272493/10^8, 262148014/10^8⟩
theorem cell4055_ok : cell4055.linearCheck = true ∨ cell4055.check = true :=
  Or.inl (by decide +kernel)

def cell4056 : QuadraticCell :=
  ⟨96, ![8, 11, 28, 74, 74], ![51, 69, 171, 447, 447], 3272493/10^8, 262185753/10^8⟩
theorem cell4056_ok : cell4056.linearCheck = true ∨ cell4056.check = true :=
  Or.inl (by decide +kernel)

def cell4057 : QuadraticCell :=
  ⟨96, ![8, 11, 28, 74, 75], ![51, 69, 171, 447, 453], 3272493/10^8, 268682278/10^8⟩
theorem cell4057_ok : cell4057.linearCheck = true ∨ cell4057.check = true :=
  Or.inl (by decide +kernel)

def cell4058 : QuadraticCell :=
  ⟨96, ![8, 11, 28, 75, 75], ![51, 69, 171, 453, 453], 3272493/10^8, 275181043/10^8⟩
theorem cell4058_ok : cell4058.linearCheck = true ∨ cell4058.check = true :=
  Or.inl (by decide +kernel)

def cell4059 : QuadraticCell :=
  ⟨96, ![8, 11, 29, 74, 75], ![51, 69, 177, 447, 453], 3272493/10^8, 262346435/10^8⟩
theorem cell4059_ok : cell4059.linearCheck = true ∨ cell4059.check = true :=
  Or.inl (by decide +kernel)

def cell4060 : QuadraticCell :=
  ⟨96, ![8, 11, 29, 75, 75], ![51, 69, 177, 453, 453], 3272493/10^8, 268840439/10^8⟩
theorem cell4060_ok : cell4060.linearCheck = true ∨ cell4060.check = true :=
  Or.inl (by decide +kernel)

def cell4061 : QuadraticCell :=
  ⟨96, ![8, 11, 30, 74, 76], ![51, 69, 183, 447, 459], 3272493/10^8, 262564395/10^8⟩
theorem cell4061_ok : cell4061.linearCheck = true ∨ cell4061.check = true :=
  Or.inl (by decide +kernel)

def cell4062 : QuadraticCell :=
  ⟨96, ![8, 11, 30, 74, 77], ![51, 69, 183, 447, 465], 3272493/10^8, 268895102/10^8⟩
theorem cell4062_ok : cell4062.linearCheck = true ∨ cell4062.check = true :=
  Or.inl (by decide +kernel)

def cell4063 : QuadraticCell :=
  ⟨96, ![8, 11, 30, 75, 75], ![51, 69, 183, 453, 453], 3272493/10^8, 262633325/10^8⟩
theorem cell4063_ok : cell4063.linearCheck = true ∨ cell4063.check = true :=
  Or.inl (by decide +kernel)

def cell4064 : QuadraticCell :=
  ⟨96, ![8, 11, 30, 75, 76], ![51, 69, 183, 453, 459], 3272493/10^8, 269055856/10^8⟩
theorem cell4064_ok : cell4064.linearCheck = true ∨ cell4064.check = true :=
  Or.inl (by decide +kernel)

def cell4065 : QuadraticCell :=
  ⟨96, ![8, 11, 30, 75, 77], ![51, 69, 183, 453, 465], 3272493/10^8, 275391500/10^8⟩
theorem cell4065_ok : cell4065.linearCheck = true ∨ cell4065.check = true :=
  Or.inl (by decide +kernel)

def cell4066 : QuadraticCell :=
  ⟨96, ![8, 11, 31, 74, 77], ![51, 69, 189, 447, 465], 3272493/10^8, 262838557/10^8⟩
theorem cell4066_ok : cell4066.linearCheck = true ∨ cell4066.check = true :=
  Or.inl (by decide +kernel)

def cell4067 : QuadraticCell :=
  ⟨96, ![8, 11, 31, 75, 76], ![51, 69, 189, 453, 459], 3272493/10^8, 263007168/10^8⟩
theorem cell4067_ok : cell4067.linearCheck = true ∨ cell4067.check = true :=
  Or.inl (by decide +kernel)

def cell4068 : QuadraticCell :=
  ⟨96, ![8, 11, 31, 75, 77], ![51, 69, 189, 453, 465], 3272493/10^8, 269327467/10^8⟩
theorem cell4068_ok : cell4068.linearCheck = true ∨ cell4068.check = true :=
  Or.inl (by decide +kernel)

def cell4069 : QuadraticCell :=
  ⟨96, ![8, 12, 32, 76, 76], ![51, 75, 195, 459, 459], 3272493/10^8, 259250887/10^8⟩
theorem cell4069_ok : cell4069.linearCheck = true ∨ cell4069.check = true :=
  Or.inr (by decide +kernel)

def cell4070 : QuadraticCell :=
  ⟨96, ![8, 12, 32, 76, 77], ![51, 75, 195, 459, 465], 3272493/10^8, 265592018/10^8⟩
theorem cell4070_ok : cell4070.linearCheck = true ∨ cell4070.check = true :=
  Or.inl (by decide +kernel)

def cell4071 : QuadraticCell :=
  ⟨96, ![8, 12, 32, 77, 77], ![51, 75, 195, 465, 465], 3272493/10^8, 271942752/10^8⟩
theorem cell4071_ok : cell4071.linearCheck = true ∨ cell4071.check = true :=
  Or.inl (by decide +kernel)

def cell4072 : QuadraticCell :=
  ⟨96, ![8, 12, 33, 76, 77], ![51, 75, 201, 459, 465], 3272493/10^8, 259894957/10^8⟩
theorem cell4072_ok : cell4072.linearCheck = true ∨ cell4072.check = true :=
  Or.inr (by decide +kernel)

def cell4073 : QuadraticCell :=
  ⟨96, ![8, 12, 33, 77, 77], ![51, 75, 201, 465, 465], 3272493/10^8, 266226228/10^8⟩
theorem cell4073_ok : cell4073.linearCheck = true ∨ cell4073.check = true :=
  Or.inl (by decide +kernel)

def cell4074 : QuadraticCell :=
  ⟨96, ![8, 13, 32, 76, 77], ![51, 81, 195, 459, 465], 3272493/10^8, 261078538/10^8⟩
theorem cell4074_ok : cell4074.linearCheck = true ∨ cell4074.check = true :=
  Or.inr (by decide +kernel)

def cell4075 : QuadraticCell :=
  ⟨96, ![8, 13, 32, 77, 77], ![51, 81, 195, 465, 465], 3272493/10^8, 267456393/10^8⟩
theorem cell4075_ok : cell4075.linearCheck = true ∨ cell4075.check = true :=
  Or.inl (by decide +kernel)

def cell4076 : QuadraticCell :=
  ⟨96, ![8, 13, 33, 77, 77], ![51, 81, 201, 465, 465], 3272493/10^8, 261684222/10^8⟩
theorem cell4076_ok : cell4076.linearCheck = true ∨ cell4076.check = true :=
  Or.inl (by decide +kernel)

def cell4077 : QuadraticCell :=
  ⟨96, ![9, 9, 24, 72, 72], ![57, 57, 147, 435, 435], 3272493/10^8, 266355851/10^8⟩
theorem cell4077_ok : cell4077.linearCheck = true ∨ cell4077.check = true :=
  Or.inl (by decide +kernel)

def cell4078 : QuadraticCell :=
  ⟨96, ![9, 9, 24, 72, 73], ![57, 57, 147, 435, 441], 3272493/10^8, 272899633/10^8⟩
theorem cell4078_ok : cell4078.linearCheck = true ∨ cell4078.check = true :=
  Or.inl (by decide +kernel)

def cell4079 : QuadraticCell :=
  ⟨96, ![9, 9, 24, 73, 73], ![57, 57, 147, 441, 441], 3272493/10^8, 279443418/10^8⟩
theorem cell4079_ok : cell4079.linearCheck = true ∨ cell4079.check = true :=
  Or.inl (by decide +kernel)

def cell4080 : QuadraticCell :=
  ⟨96, ![9, 9, 25, 72, 72], ![57, 57, 153, 435, 435], 3272493/10^8, 259812070/10^8⟩
theorem cell4080_ok : cell4080.linearCheck = true ∨ cell4080.check = true :=
  Or.inr (by decide +kernel)

def cell4081 : QuadraticCell :=
  ⟨96, ![9, 9, 25, 72, 73], ![57, 57, 153, 435, 441], 3272493/10^8, 266355851/10^8⟩
theorem cell4081_ok : cell4081.linearCheck = true ∨ cell4081.check = true :=
  Or.inl (by decide +kernel)

def cell4082 : QuadraticCell :=
  ⟨96, ![9, 9, 25, 73, 73], ![57, 57, 153, 441, 441], 3272493/10^8, 272899633/10^8⟩
theorem cell4082_ok : cell4082.linearCheck = true ∨ cell4082.check = true :=
  Or.inl (by decide +kernel)

def cell4083 : QuadraticCell :=
  ⟨96, ![9, 9, 26, 70, 70], ![57, 57, 159, 423, 423], 3272493/10^8, 227249030/10^8⟩
theorem cell4083_ok : cell4083.linearCheck = true ∨ cell4083.check = true :=
  Or.inl (by decide +kernel)

def cell4084 : QuadraticCell :=
  ⟨96, ![9, 9, 26, 72, 73], ![57, 57, 159, 435, 441], 3272493/10^8, 259827872/10^8⟩
theorem cell4084_ok : cell4084.linearCheck = true ∨ cell4084.check = true :=
  Or.inr (by decide +kernel)

def cell4085 : QuadraticCell :=
  ⟨96, ![9, 9, 26, 73, 73], ![57, 57, 159, 441, 441], 3272493/10^8, 266371609/10^8⟩
theorem cell4085_ok : cell4085.linearCheck = true ∨ cell4085.check = true :=
  Or.inl (by decide +kernel)

def cell4086 : QuadraticCell :=
  ⟨96, ![9, 9, 27, 70, 70], ![57, 57, 165, 423, 423], 3272493/10^8, 220758065/10^8⟩
theorem cell4086_ok : cell4086.linearCheck = true ∨ cell4086.check = true :=
  Or.inl (by decide +kernel)

def cell4087 : QuadraticCell :=
  ⟨96, ![9, 9, 27, 70, 71], ![57, 57, 165, 423, 429], 3272493/10^8, 227245956/10^8⟩
theorem cell4087_ok : cell4087.linearCheck = true ∨ cell4087.check = true :=
  Or.inl (by decide +kernel)

def cell4088 : QuadraticCell :=
  ⟨96, ![9, 9, 27, 73, 73], ![57, 57, 165, 441, 441], 3272493/10^8, 259889535/10^8⟩
theorem cell4088_ok : cell4088.linearCheck = true ∨ cell4088.check = true :=
  Or.inr (by decide +kernel)

def cell4089 : QuadraticCell :=
  ⟨96, ![9, 9, 28, 70, 70], ![57, 57, 171, 423, 423], 3272493/10^8, 214341363/10^8⟩
theorem cell4089_ok : cell4089.linearCheck = true ∨ cell4089.check = true :=
  Or.inl (by decide +kernel)

def cell4090 : QuadraticCell :=
  ⟨96, ![9, 9, 28, 70, 71], ![57, 57, 171, 423, 429], 3272493/10^8, 220834153/10^8⟩
theorem cell4090_ok : cell4090.linearCheck = true ∨ cell4090.check = true :=
  Or.inl (by decide +kernel)

def cell4091 : QuadraticCell :=
  ⟨96, ![9, 9, 28, 71, 71], ![57, 57, 171, 429, 429], 3272493/10^8, 227329870/10^8⟩
theorem cell4091_ok : cell4091.linearCheck = true ∨ cell4091.check = true :=
  Or.inl (by decide +kernel)

def cell4092 : QuadraticCell :=
  ⟨96, ![9, 9, 28, 74, 74], ![57, 57, 171, 447, 447], 3272493/10^8, 266534578/10^8⟩
theorem cell4092_ok : cell4092.linearCheck = true ∨ cell4092.check = true :=
  Or.inl (by decide +kernel)

def cell4093 : QuadraticCell :=
  ⟨96, ![9, 9, 28, 74, 75], ![57, 57, 171, 447, 453], 3272493/10^8, 273015392/10^8⟩
theorem cell4093_ok : cell4093.linearCheck = true ∨ cell4093.check = true :=
  Or.inl (by decide +kernel)

def cell4094 : QuadraticCell :=
  ⟨96, ![9, 9, 28, 75, 75], ![57, 57, 171, 453, 453], 3272493/10^8, 279499143/10^8⟩
theorem cell4094_ok : cell4094.linearCheck = true ∨ cell4094.check = true :=
  Or.inl (by decide +kernel)

def cell4095 : QuadraticCell :=
  ⟨96, ![9, 9, 29, 70, 70], ![57, 57, 177, 423, 423], 3272493/10^8, 208034534/10^8⟩
theorem cell4095_ok : cell4095.linearCheck = true ∨ cell4095.check = true :=
  Or.inl (by decide +kernel)

def cell4096 : QuadraticCell :=
  ⟨96, ![9, 9, 29, 70, 71], ![57, 57, 177, 423, 429], 3272493/10^8, 214533790/10^8⟩
theorem cell4096_ok : cell4096.linearCheck = true ∨ cell4096.check = true :=
  Or.inl (by decide +kernel)

def cell4097 : QuadraticCell :=
  ⟨96, ![9, 9, 29, 71, 71], ![57, 57, 177, 429, 429], 3272493/10^8, 221035674/10^8⟩
theorem cell4097_ok : cell4097.linearCheck = true ∨ cell4097.check = true :=
  Or.inl (by decide +kernel)

def cell4098 : QuadraticCell :=
  ⟨96, ![9, 9, 29, 74, 74], ![57, 57, 177, 447, 447], 3272493/10^8, 260236316/10^8⟩
theorem cell4098_ok : cell4098.linearCheck = true ∨ cell4098.check = true :=
  Or.inr (by decide +kernel)

def cell4099 : QuadraticCell :=
  ⟨96, ![9, 9, 29, 74, 75], ![57, 57, 177, 447, 453], 3272493/10^8, 266710992/10^8⟩
theorem cell4099_ok : cell4099.linearCheck = true ∨ cell4099.check = true :=
  Or.inl (by decide +kernel)

def cell4100 : QuadraticCell :=
  ⟨96, ![9, 9, 29, 75, 75], ![57, 57, 177, 453, 453], 3272493/10^8, 273188962/10^8⟩
theorem cell4100_ok : cell4100.linearCheck = true ∨ cell4100.check = true :=
  Or.inl (by decide +kernel)

def cell4101 : QuadraticCell :=
  ⟨96, ![9, 9, 30, 72, 72], ![57, 57, 183, 435, 435], 3272493/10^8, 227972153/10^8⟩
theorem cell4101_ok : cell4101.linearCheck = true ∨ cell4101.check = true :=
  Or.inl (by decide +kernel)

def cell4102 : QuadraticCell :=
  ⟨96, ![9, 9, 30, 74, 75], ![57, 57, 183, 447, 453], 3272493/10^8, 260551042/10^8⟩
theorem cell4102_ok : cell4102.linearCheck = true ∨ cell4102.check = true :=
  Or.inr (by decide +kernel)

def cell4103 : QuadraticCell :=
  ⟨96, ![9, 9, 30, 75, 75], ![57, 57, 183, 453, 453], 3272493/10^8, 267021167/10^8⟩
theorem cell4103_ok : cell4103.linearCheck = true ∨ cell4103.check = true :=
  Or.inl (by decide +kernel)

def cell4104 : QuadraticCell :=
  ⟨96, ![9, 9, 31, 72, 72], ![57, 57, 189, 435, 435], 3272493/10^8, 222025257/10^8⟩
theorem cell4104_ok : cell4104.linearCheck = true ∨ cell4104.check = true :=
  Or.inl (by decide +kernel)

def cell4105 : QuadraticCell :=
  ⟨96, ![9, 9, 31, 72, 73], ![57, 57, 189, 435, 441], 3272493/10^8, 228562963/10^8⟩
theorem cell4105_ok : cell4105.linearCheck = true ∨ cell4105.check = true :=
  Or.inl (by decide +kernel)

def cell4106 : QuadraticCell :=
  ⟨96, ![9, 9, 31, 75, 75], ![57, 57, 189, 453, 453], 3272493/10^8, 261033183/10^8⟩
theorem cell4106_ok : cell4106.linearCheck = true ∨ cell4106.check = true :=
  Or.inr (by decide +kernel)

def cell4107 : QuadraticCell :=
  ⟨96, ![9, 10, 28, 73, 75], ![57, 63, 171, 441, 453], 3272493/10^8, 262865211/10^8⟩
theorem cell4107_ok : cell4107.linearCheck = true ∨ cell4107.check = true :=
  Or.inl (by decide +kernel)

def cell4108 : QuadraticCell :=
  ⟨96, ![9, 10, 28, 74, 74], ![57, 63, 171, 447, 447], 3272493/10^8, 262902191/10^8⟩
theorem cell4108_ok : cell4108.linearCheck = true ∨ cell4108.check = true :=
  Or.inl (by decide +kernel)

def cell4109 : QuadraticCell :=
  ⟨96, ![9, 10, 28, 74, 75], ![57, 63, 171, 447, 453], 3272493/10^8, 269400086/10^8⟩
theorem cell4109_ok : cell4109.linearCheck = true ∨ cell4109.check = true :=
  Or.inl (by decide +kernel)

def cell4110 : QuadraticCell :=
  ⟨96, ![9, 10, 28, 75, 75], ![57, 63, 171, 453, 453], 3272493/10^8, 275900152/10^8⟩
theorem cell4110_ok : cell4110.linearCheck = true ∨ cell4110.check = true :=
  Or.inl (by decide +kernel)

def cell4111 : QuadraticCell :=
  ⟨96, ![9, 10, 29, 74, 75], ![57, 63, 177, 447, 453], 3272493/10^8, 263061369/10^8⟩
theorem cell4111_ok : cell4111.linearCheck = true ∨ cell4111.check = true :=
  Or.inl (by decide +kernel)

def cell4112 : QuadraticCell :=
  ⟨96, ![9, 10, 29, 75, 75], ![57, 63, 177, 453, 453], 3272493/10^8, 269556786/10^8⟩
theorem cell4112_ok : cell4112.linearCheck = true ∨ cell4112.check = true :=
  Or.inl (by decide +kernel)

def cell4113 : QuadraticCell :=
  ⟨96, ![9, 10, 30, 74, 76], ![57, 63, 183, 447, 459], 3272493/10^8, 263277843/10^8⟩
theorem cell4113_ok : cell4113.linearCheck = true ∨ cell4113.check = true :=
  Or.inl (by decide +kernel)

def cell4114 : QuadraticCell :=
  ⟨96, ![9, 10, 30, 74, 77], ![57, 63, 183, 447, 465], 3272493/10^8, 269611470/10^8⟩
theorem cell4114_ok : cell4114.linearCheck = true ∨ cell4114.check = true :=
  Or.inl (by decide +kernel)

def cell4115 : QuadraticCell :=
  ⟨96, ![9, 10, 30, 75, 75], ![57, 63, 183, 453, 453], 3272493/10^8, 263346012/10^8⟩
theorem cell4115_ok : cell4115.linearCheck = true ∨ cell4115.check = true :=
  Or.inl (by decide +kernel)

def cell4116 : QuadraticCell :=
  ⟨96, ![9, 10, 30, 75, 76], ![57, 63, 183, 453, 459], 3272493/10^8, 269770758/10^8⟩
theorem cell4116_ok : cell4116.linearCheck = true ∨ cell4116.check = true :=
  Or.inl (by decide +kernel)

def cell4117 : QuadraticCell :=
  ⟨96, ![9, 10, 30, 75, 77], ![57, 63, 183, 453, 465], 3272493/10^8, 276109207/10^8⟩
theorem cell4117_ok : cell4117.linearCheck = true ∨ cell4117.check = true :=
  Or.inl (by decide +kernel)

def cell4118 : QuadraticCell :=
  ⟨96, ![9, 10, 31, 74, 77], ![57, 63, 189, 447, 465], 3272493/10^8, 263550543/10^8⟩
theorem cell4118_ok : cell4118.linearCheck = true ∨ cell4118.check = true :=
  Or.inl (by decide +kernel)

def cell4119 : QuadraticCell :=
  ⟨96, ![9, 10, 31, 75, 76], ![57, 63, 189, 453, 459], 3272493/10^8, 263717635/10^8⟩
theorem cell4119_ok : cell4119.linearCheck = true ∨ cell4119.check = true :=
  Or.inl (by decide +kernel)

def cell4120 : QuadraticCell :=
  ⟨96, ![9, 10, 31, 75, 77], ![57, 63, 189, 453, 465], 3272493/10^8, 270040948/10^8⟩
theorem cell4120_ok : cell4120.linearCheck = true ∨ cell4120.check = true :=
  Or.inl (by decide +kernel)

def cell4121 : QuadraticCell :=
  ⟨96, ![9, 11, 28, 74, 75], ![57, 69, 171, 447, 453], 3272493/10^8, 265540339/10^8⟩
theorem cell4121_ok : cell4121.linearCheck = true ∨ cell4121.check = true :=
  Or.inl (by decide +kernel)

def cell4122 : QuadraticCell :=
  ⟨96, ![9, 11, 28, 75, 75], ![57, 69, 171, 453, 453], 3272493/10^8, 272053924/10^8⟩
theorem cell4122_ok : cell4122.linearCheck = true ∨ cell4122.check = true :=
  Or.inl (by decide +kernel)

def cell4123 : QuadraticCell :=
  ⟨96, ![9, 11, 29, 75, 75], ![57, 69, 177, 453, 453], 3272493/10^8, 265680408/10^8⟩
theorem cell4123_ok : cell4123.linearCheck = true ∨ cell4123.check = true :=
  Or.inl (by decide +kernel)

def cell4124 : QuadraticCell :=
  ⟨96, ![9, 11, 30, 74, 76], ![57, 69, 183, 447, 459], 3272493/10^8, 259370222/10^8⟩
theorem cell4124_ok : cell4124.linearCheck = true ∨ cell4124.check = true :=
  Or.inr (by decide +kernel)

def cell4125 : QuadraticCell :=
  ⟨96, ![9, 11, 30, 74, 77], ![57, 69, 183, 447, 465], 3272493/10^8, 265735320/10^8⟩
theorem cell4125_ok : cell4125.linearCheck = true ∨ cell4125.check = true :=
  Or.inl (by decide +kernel)

def cell4126 : QuadraticCell :=
  ⟨96, ![9, 11, 30, 75, 75], ![57, 69, 183, 453, 453], 3272493/10^8, 259429892/10^8⟩
theorem cell4126_ok : cell4126.linearCheck = true ∨ cell4126.check = true :=
  Or.inr (by decide +kernel)

def cell4127 : QuadraticCell :=
  ⟨96, ![9, 11, 30, 75, 76], ![57, 69, 183, 453, 459], 3272493/10^8, 265878036/10^8⟩
theorem cell4127_ok : cell4127.linearCheck = true ∨ cell4127.check = true :=
  Or.inl (by decide +kernel)

def cell4128 : QuadraticCell :=
  ⟨96, ![9, 11, 30, 75, 77], ![57, 69, 183, 453, 465], 3272493/10^8, 272246926/10^8⟩
theorem cell4128_ok : cell4128.linearCheck = true ∨ cell4128.check = true :=
  Or.inl (by decide +kernel)

def cell4129 : QuadraticCell :=
  ⟨96, ![9, 11, 31, 74, 77], ![57, 69, 189, 447, 465], 3272493/10^8, 259626598/10^8⟩
theorem cell4129_ok : cell4129.linearCheck = true ∨ cell4129.check = true :=
  Or.inr (by decide +kernel)

def cell4130 : QuadraticCell :=
  ⟨96, ![9, 11, 31, 75, 76], ![57, 69, 189, 453, 459], 3272493/10^8, 259776876/10^8⟩
theorem cell4130_ok : cell4130.linearCheck = true ∨ cell4130.check = true :=
  Or.inr (by decide +kernel)

def cell4131 : QuadraticCell :=
  ⟨96, ![9, 11, 31, 75, 77], ![57, 69, 189, 453, 465], 3272493/10^8, 266132248/10^8⟩
theorem cell4131_ok : cell4131.linearCheck = true ∨ cell4131.check = true :=
  Or.inl (by decide +kernel)

def cell4132 : QuadraticCell :=
  ⟨96, ![9, 12, 32, 76, 77], ![57, 75, 195, 459, 465], 3272493/10^8, 262469577/10^8⟩
theorem cell4132_ok : cell4132.linearCheck = true ∨ cell4132.check = true :=
  Or.inl (by decide +kernel)

def cell4133 : QuadraticCell :=
  ⟨96, ![9, 12, 32, 77, 77], ![57, 75, 195, 465, 465], 3272493/10^8, 268852847/10^8⟩
theorem cell4133_ok : cell4133.linearCheck = true ∨ cell4133.check = true :=
  Or.inl (by decide +kernel)

def cell4134 : QuadraticCell :=
  ⟨96, ![9, 12, 33, 77, 77], ![57, 75, 201, 465, 465], 3272493/10^8, 263069187/10^8⟩
theorem cell4134_ok : cell4134.linearCheck = true ∨ cell4134.check = true :=
  Or.inl (by decide +kernel)

def cell4135 : QuadraticCell :=
  ⟨96, ![9, 13, 32, 77, 77], ![57, 81, 195, 465, 465], 3272493/10^8, 264470489/10^8⟩
theorem cell4135_ok : cell4135.linearCheck = true ∨ cell4135.check = true :=
  Or.inl (by decide +kernel)

def cell4136 : QuadraticCell :=
  ⟨96, ![10, 10, 26, 74, 74], ![63, 63, 159, 447, 447], 3272493/10^8, 272356985/10^8⟩
theorem cell4136_ok : cell4136.linearCheck = true ∨ cell4136.check = true :=
  Or.inl (by decide +kernel)

def cell4137 : QuadraticCell :=
  ⟨96, ![10, 10, 26, 74, 75], ![63, 63, 159, 447, 453], 3272493/10^8, 278873440/10^8⟩
theorem cell4137_ok : cell4137.linearCheck = true ∨ cell4137.check = true :=
  Or.inl (by decide +kernel)

def cell4138 : QuadraticCell :=
  ⟨96, ![10, 10, 26, 75, 75], ![63, 63, 159, 453, 453], 3272493/10^8, 285391147/10^8⟩
theorem cell4138_ok : cell4138.linearCheck = true ∨ cell4138.check = true :=
  Or.inl (by decide +kernel)

def cell4139 : QuadraticCell :=
  ⟨96, ![10, 10, 27, 74, 74], ![63, 63, 165, 447, 447], 3272493/10^8, 265841874/10^8⟩
theorem cell4139_ok : cell4139.linearCheck = true ∨ cell4139.check = true :=
  Or.inl (by decide +kernel)

def cell4140 : QuadraticCell :=
  ⟨96, ![10, 10, 27, 74, 75], ![63, 63, 165, 447, 453], 3272493/10^8, 272356985/10^8⟩
theorem cell4140_ok : cell4140.linearCheck = true ∨ cell4140.check = true :=
  Or.inl (by decide +kernel)

def cell4141 : QuadraticCell :=
  ⟨96, ![10, 10, 27, 75, 75], ![63, 63, 165, 453, 453], 3272493/10^8, 278873440/10^8⟩
theorem cell4141_ok : cell4141.linearCheck = true ∨ cell4141.check = true :=
  Or.inl (by decide +kernel)

def cell4142 : QuadraticCell :=
  ⟨96, ![10, 10, 28, 74, 75], ![63, 63, 171, 447, 453], 3272493/10^8, 265896693/10^8⟩
theorem cell4142_ok : cell4142.linearCheck = true ∨ cell4142.check = true :=
  Or.inl (by decide +kernel)

def cell4143 : QuadraticCell :=
  ⟨96, ![10, 10, 28, 74, 76], ![63, 63, 171, 447, 459], 3272493/10^8, 272356985/10^8⟩
theorem cell4143_ok : cell4143.linearCheck = true ∨ cell4143.check = true :=
  Or.inl (by decide +kernel)

def cell4144 : QuadraticCell :=
  ⟨96, ![10, 10, 28, 74, 77], ![63, 63, 171, 447, 465], 3272493/10^8, 278741858/10^8⟩
theorem cell4144_ok : cell4144.linearCheck = true ∨ cell4144.check = true :=
  Or.inl (by decide +kernel)

def cell4145 : QuadraticCell :=
  ⟨96, ![10, 10, 28, 75, 75], ![63, 63, 171, 453, 453], 3272493/10^8, 272410829/10^8⟩
theorem cell4145_ok : cell4145.linearCheck = true ∨ cell4145.check = true :=
  Or.inl (by decide +kernel)

def cell4146 : QuadraticCell :=
  ⟨96, ![10, 10, 28, 75, 76], ![63, 63, 171, 453, 459], 3272493/10^8, 278873440/10^8⟩
theorem cell4146_ok : cell4146.linearCheck = true ∨ cell4146.check = true :=
  Or.inl (by decide +kernel)

def cell4147 : QuadraticCell :=
  ⟨96, ![10, 10, 28, 75, 77], ![63, 63, 171, 453, 465], 3272493/10^8, 285261287/10^8⟩
theorem cell4147_ok : cell4147.linearCheck = true ∨ cell4147.check = true :=
  Or.inl (by decide +kernel)

def cell4148 : QuadraticCell :=
  ⟨96, ![10, 10, 29, 72, 72], ![63, 63, 177, 435, 435], 3272493/10^8, 226855988/10^8⟩
theorem cell4148_ok : cell4148.linearCheck = true ∨ cell4148.check = true :=
  Or.inl (by decide +kernel)

def cell4149 : QuadraticCell :=
  ⟨96, ![10, 10, 29, 74, 75], ![63, 63, 177, 447, 453], 3272493/10^8, 259525448/10^8⟩
theorem cell4149_ok : cell4149.linearCheck = true ∨ cell4149.check = true :=
  Or.inr (by decide +kernel)

def cell4150 : QuadraticCell :=
  ⟨96, ![10, 10, 29, 74, 76], ![63, 63, 177, 447, 459], 3272493/10^8, 265979838/10^8⟩
theorem cell4150_ok : cell4150.linearCheck = true ∨ cell4150.check = true :=
  Or.inl (by decide +kernel)

def cell4151 : QuadraticCell :=
  ⟨96, ![10, 10, 29, 74, 77], ![63, 63, 177, 447, 465], 3272493/10^8, 272356985/10^8⟩
theorem cell4151_ok : cell4151.linearCheck = true ∨ cell4151.check = true :=
  Or.inl (by decide +kernel)

def cell4152 : QuadraticCell :=
  ⟨96, ![10, 10, 29, 75, 75], ![63, 63, 177, 453, 453], 3272493/10^8, 266036005/10^8⟩
theorem cell4152_ok : cell4152.linearCheck = true ∨ cell4152.check = true :=
  Or.inl (by decide +kernel)

def cell4153 : QuadraticCell :=
  ⟨96, ![10, 10, 29, 75, 76], ![63, 63, 177, 453, 459], 3272493/10^8, 272492995/10^8⟩
theorem cell4153_ok : cell4153.linearCheck = true ∨ cell4153.check = true :=
  Or.inl (by decide +kernel)

def cell4154 : QuadraticCell :=
  ⟨96, ![10, 10, 29, 75, 77], ![63, 63, 177, 453, 465], 3272493/10^8, 278873440/10^8⟩
theorem cell4154_ok : cell4154.linearCheck = true ∨ cell4154.check = true :=
  Or.inl (by decide +kernel)

def cell4155 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 72, 72], ![63, 63, 183, 435, 435], 3272493/10^8, 220616651/10^8⟩
theorem cell4155_ok : cell4155.linearCheck = true ∨ cell4155.check = true :=
  Or.inl (by decide +kernel)

def cell4156 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 72, 73], ![63, 63, 183, 435, 441], 3272493/10^8, 227159596/10^8⟩
theorem cell4156_ok : cell4156.linearCheck = true ∨ cell4156.check = true :=
  Or.inl (by decide +kernel)

def cell4157 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 74, 76], ![63, 63, 183, 447, 459], 3272493/10^8, 259724447/10^8⟩
theorem cell4157_ok : cell4157.linearCheck = true ∨ cell4157.check = true :=
  Or.inr (by decide +kernel)

def cell4158 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 74, 77], ![63, 63, 183, 447, 465], 3272493/10^8, 266090927/10^8⟩
theorem cell4158_ok : cell4158.linearCheck = true ∨ cell4158.check = true :=
  Or.inl (by decide +kernel)

def cell4159 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 74, 78], ![63, 63, 183, 447, 471], 3272493/10^8, 272356985/10^8⟩
theorem cell4159_ok : cell4159.linearCheck = true ∨ cell4159.check = true :=
  Or.inl (by decide +kernel)

def cell4160 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 74, 79], ![63, 63, 183, 447, 477], 3272493/10^8, 278503462/10^8⟩
theorem cell4160_ok : cell4160.linearCheck = true ∨ cell4160.check = true :=
  Or.inl (by decide +kernel)

def cell4161 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 75, 75], ![63, 63, 183, 453, 453], 3272493/10^8, 259783723/10^8⟩
theorem cell4161_ok : cell4161.linearCheck = true ∨ cell4161.check = true :=
  Or.inr (by decide +kernel)

def cell4162 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 75, 76], ![63, 63, 183, 453, 459], 3272493/10^8, 266232884/10^8⟩
theorem cell4162_ok : cell4162.linearCheck = true ∨ cell4162.check = true :=
  Or.inl (by decide +kernel)

def cell4163 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 75, 77], ![63, 63, 183, 453, 465], 3272493/10^8, 272603104/10^8⟩
theorem cell4163_ok : cell4163.linearCheck = true ∨ cell4163.check = true :=
  Or.inl (by decide +kernel)

def cell4164 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 75, 78], ![63, 63, 183, 453, 471], 3272493/10^8, 278873440/10^8⟩
theorem cell4164_ok : cell4164.linearCheck = true ∨ cell4164.check = true :=
  Or.inl (by decide +kernel)

def cell4165 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 75, 79], ![63, 63, 183, 453, 477], 3272493/10^8, 285024510/10^8⟩
theorem cell4165_ok : cell4165.linearCheck = true ∨ cell4165.check = true :=
  Or.inl (by decide +kernel)

def cell4166 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 76, 76], ![63, 63, 183, 459, 459], 3272493/10^8, 272686555/10^8⟩
theorem cell4166_ok : cell4166.linearCheck = true ∨ cell4166.check = true :=
  Or.inl (by decide +kernel)

def cell4167 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 76, 77], ![63, 63, 183, 459, 465], 3272493/10^8, 279062575/10^8⟩
theorem cell4167_ok : cell4167.linearCheck = true ∨ cell4167.check = true :=
  Or.inl (by decide +kernel)

def cell4168 : QuadraticCell :=
  ⟨96, ![10, 10, 30, 77, 77], ![63, 63, 183, 465, 465], 3272493/10^8, 285446190/10^8⟩
theorem cell4168_ok : cell4168.linearCheck = true ∨ cell4168.check = true :=
  Or.inl (by decide +kernel)

def cell4169 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 72, 72], ![63, 63, 189, 435, 435], 3272493/10^8, 214543784/10^8⟩
theorem cell4169_ok : cell4169.linearCheck = true ∨ cell4169.check = true :=
  Or.inl (by decide +kernel)

def cell4170 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 72, 73], ![63, 63, 189, 435, 441], 3272493/10^8, 221087509/10^8⟩
theorem cell4170_ok : cell4170.linearCheck = true ∨ cell4170.check = true :=
  Or.inl (by decide +kernel)

def cell4171 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 72, 74], ![63, 63, 189, 435, 447], 3272493/10^8, 227619792/10^8⟩
theorem cell4171_ok : cell4171.linearCheck = true ∨ cell4171.check = true :=
  Or.inl (by decide +kernel)

def cell4172 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 73, 73], ![63, 63, 189, 441, 441], 3272493/10^8, 227631240/10^8⟩
theorem cell4172_ok : cell4172.linearCheck = true ∨ cell4172.check = true :=
  Or.inl (by decide +kernel)

def cell4173 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 74, 77], ![63, 63, 189, 447, 465], 3272493/10^8, 259980064/10^8⟩
theorem cell4173_ok : cell4173.linearCheck = true ∨ cell4173.check = true :=
  Or.inr (by decide +kernel)

def cell4174 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 74, 78], ![63, 63, 189, 447, 471], 3272493/10^8, 266229449/10^8⟩
theorem cell4174_ok : cell4174.linearCheck = true ∨ cell4174.check = true :=
  Or.inl (by decide +kernel)

def cell4175 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 74, 79], ![63, 63, 189, 447, 477], 3272493/10^8, 272356985/10^8⟩
theorem cell4175_ok : cell4175.linearCheck = true ∨ cell4175.check = true :=
  Or.inl (by decide +kernel)

def cell4176 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 75, 76], ![63, 63, 189, 453, 459], 3272493/10^8, 260129557/10^8⟩
theorem cell4176_ok : cell4176.linearCheck = true ∨ cell4176.check = true :=
  Or.inr (by decide +kernel)

def cell4177 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 75, 77], ![63, 63, 189, 453, 465], 3272493/10^8, 266486359/10^8⟩
theorem cell4177_ok : cell4177.linearCheck = true ∨ cell4177.check = true :=
  Or.inl (by decide +kernel)

def cell4178 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 75, 78], ![63, 63, 189, 453, 471], 3272493/10^8, 272740651/10^8⟩
theorem cell4178_ok : cell4178.linearCheck = true ∨ cell4178.check = true :=
  Or.inl (by decide +kernel)

def cell4179 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 75, 79], ![63, 63, 189, 453, 477], 3272493/10^8, 278873440/10^8⟩
theorem cell4179_ok : cell4179.linearCheck = true ∨ cell4179.check = true :=
  Or.inl (by decide +kernel)

def cell4180 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 76, 76], ![63, 63, 189, 459, 459], 3272493/10^8, 266573437/10^8⟩
theorem cell4180_ok : cell4180.linearCheck = true ∨ cell4180.check = true :=
  Or.inl (by decide +kernel)

def cell4181 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 76, 77], ![63, 63, 189, 459, 465], 3272493/10^8, 272936715/10^8⟩
theorem cell4181_ok : cell4181.linearCheck = true ∨ cell4181.check = true :=
  Or.inl (by decide +kernel)

def cell4182 : QuadraticCell :=
  ⟨96, ![10, 10, 31, 77, 77], ![63, 63, 189, 465, 465], 3272493/10^8, 279308336/10^8⟩
theorem cell4182_ok : cell4182.linearCheck = true ∨ cell4182.check = true :=
  Or.inl (by decide +kernel)

def cell4183 : QuadraticCell :=
  ⟨96, ![10, 10, 32, 74, 78], ![63, 63, 195, 447, 471], 3272493/10^8, 260291040/10^8⟩
theorem cell4183_ok : cell4183.linearCheck = true ∨ cell4183.check = true :=
  Or.inr (by decide +kernel)

def cell4184 : QuadraticCell :=
  ⟨96, ![10, 10, 32, 74, 79], ![63, 63, 195, 447, 477], 3272493/10^8, 266394770/10^8⟩
theorem cell4184_ok : cell4184.linearCheck = true ∨ cell4184.check = true :=
  Or.inl (by decide +kernel)

def cell4185 : QuadraticCell :=
  ⟨96, ![10, 10, 32, 75, 77], ![63, 63, 195, 453, 465], 3272493/10^8, 260561121/10^8⟩
theorem cell4185_ok : cell4185.linearCheck = true ∨ cell4185.check = true :=
  Or.inr (by decide +kernel)

def cell4186 : QuadraticCell :=
  ⟨96, ![10, 10, 32, 75, 78], ![63, 63, 195, 453, 471], 3272493/10^8, 266795185/10^8⟩
theorem cell4186_ok : cell4186.linearCheck = true ∨ cell4186.check = true :=
  Or.inl (by decide +kernel)

def cell4187 : QuadraticCell :=
  ⟨96, ![10, 10, 32, 75, 79], ![63, 63, 195, 453, 477], 3272493/10^8, 272905009/10^8⟩
theorem cell4187_ok : cell4187.linearCheck = true ∨ cell4187.check = true :=
  Or.inl (by decide +kernel)

def cell4188 : QuadraticCell :=
  ⟨96, ![10, 10, 32, 76, 76], ![63, 63, 195, 459, 459], 3272493/10^8, 260652620/10^8⟩
theorem cell4188_ok : cell4188.linearCheck = true ∨ cell4188.check = true :=
  Or.inr (by decide +kernel)

def cell4189 : QuadraticCell :=
  ⟨96, ![10, 10, 32, 76, 77], ![63, 63, 195, 459, 465], 3272493/10^8, 266999708/10^8⟩
theorem cell4189_ok : cell4189.linearCheck = true ∨ cell4189.check = true :=
  Or.inl (by decide +kernel)

def cell4190 : QuadraticCell :=
  ⟨96, ![10, 10, 32, 77, 77], ![63, 63, 195, 465, 465], 3272493/10^8, 273356073/10^8⟩
theorem cell4190_ok : cell4190.linearCheck = true ∨ cell4190.check = true :=
  Or.inl (by decide +kernel)

def cell4191 : QuadraticCell :=
  ⟨96, ![10, 10, 33, 74, 74], ![63, 63, 201, 447, 447], 3272493/10^8, 229189655/10^8⟩
theorem cell4191_ok : cell4191.linearCheck = true ∨ cell4191.check = true :=
  Or.inr (by decide +kernel)

def cell4192 : QuadraticCell :=
  ⟨96, ![10, 10, 33, 74, 79], ![63, 63, 201, 447, 477], 3272493/10^8, 260655848/10^8⟩
theorem cell4192_ok : cell4192.linearCheck = true ∨ cell4192.check = true :=
  Or.inr (by decide +kernel)

def cell4193 : QuadraticCell :=
  ⟨96, ![10, 10, 33, 75, 78], ![63, 63, 201, 453, 471], 3272493/10^8, 261076147/10^8⟩
theorem cell4193_ok : cell4193.linearCheck = true ∨ cell4193.check = true :=
  Or.inr (by decide +kernel)

def cell4194 : QuadraticCell :=
  ⟨96, ![10, 10, 33, 75, 79], ![63, 63, 201, 453, 477], 3272493/10^8, 267157851/10^8⟩
theorem cell4194_ok : cell4194.linearCheck = true ∨ cell4194.check = true :=
  Or.inl (by decide +kernel)

def cell4195 : QuadraticCell :=
  ⟨96, ![10, 10, 33, 76, 77], ![63, 63, 201, 459, 465], 3272493/10^8, 261290695/10^8⟩
theorem cell4195_ok : cell4195.linearCheck = true ∨ cell4195.check = true :=
  Or.inr (by decide +kernel)

def cell4196 : QuadraticCell :=
  ⟨96, ![10, 10, 33, 77, 77], ![63, 63, 201, 465, 465], 3272493/10^8, 267628102/10^8⟩
theorem cell4196_ok : cell4196.linearCheck = true ∨ cell4196.check = true :=
  Or.inl (by decide +kernel)

def cell4197 : QuadraticCell :=
  ⟨96, ![10, 10, 34, 74, 74], ![63, 63, 207, 447, 447], 3272493/10^8, 223846722/10^8⟩
theorem cell4197_ok : cell4197.linearCheck = true ∨ cell4197.check = true :=
  Or.inl (by decide +kernel)

def cell4198 : QuadraticCell :=
  ⟨96, ![10, 10, 34, 74, 75], ![63, 63, 207, 447, 453], 3272493/10^8, 230303398/10^8⟩
theorem cell4198_ok : cell4198.linearCheck = true ∨ cell4198.check = true :=
  Or.inr (by decide +kernel)

def cell4199 : QuadraticCell :=
  ⟨96, ![10, 10, 35, 74, 74], ![63, 63, 213, 447, 447], 3272493/10^8, 218836654/10^8⟩
theorem cell4199_ok : cell4199.linearCheck = true ∨ cell4199.check = true :=
  Or.inl (by decide +kernel)

def cell4200 : QuadraticCell :=
  ⟨96, ![10, 10, 35, 74, 75], ![63, 63, 213, 447, 453], 3272493/10^8, 225272306/10^8⟩
theorem cell4200_ok : cell4200.linearCheck = true ∨ cell4200.check = true :=
  Or.inl (by decide +kernel)

def cell4201 : QuadraticCell :=
  ⟨96, ![10, 11, 26, 74, 74], ![63, 69, 159, 447, 447], 3272493/10^8, 268628319/10^8⟩
theorem cell4201_ok : cell4201.linearCheck = true ∨ cell4201.check = true :=
  Or.inl (by decide +kernel)

def cell4202 : QuadraticCell :=
  ⟨96, ![10, 11, 26, 74, 75], ![63, 69, 159, 447, 453], 3272493/10^8, 275155266/10^8⟩
theorem cell4202_ok : cell4202.linearCheck = true ∨ cell4202.check = true :=
  Or.inl (by decide +kernel)

def cell4203 : QuadraticCell :=
  ⟨96, ![10, 11, 26, 75, 75], ![63, 69, 159, 453, 453], 3272493/10^8, 281682995/10^8⟩
theorem cell4203_ok : cell4203.linearCheck = true ∨ cell4203.check = true :=
  Or.inl (by decide +kernel)

def cell4204 : QuadraticCell :=
  ⟨96, ![10, 11, 27, 74, 74], ![63, 69, 165, 447, 447], 3272493/10^8, 262102213/10^8⟩
theorem cell4204_ok : cell4204.linearCheck = true ∨ cell4204.check = true :=
  Or.inl (by decide +kernel)

def cell4205 : QuadraticCell :=
  ⟨96, ![10, 11, 27, 74, 75], ![63, 69, 165, 447, 453], 3272493/10^8, 268628319/10^8⟩
theorem cell4205_ok : cell4205.linearCheck = true ∨ cell4205.check = true :=
  Or.inl (by decide +kernel)

def cell4206 : QuadraticCell :=
  ⟨96, ![10, 11, 27, 75, 75], ![63, 69, 165, 453, 453], 3272493/10^8, 275155266/10^8⟩
theorem cell4206_ok : cell4206.linearCheck = true ∨ cell4206.check = true :=
  Or.inl (by decide +kernel)

def cell4207 : QuadraticCell :=
  ⟨96, ![10, 11, 28, 72, 72], ![63, 69, 171, 435, 435], 3272493/10^8, 229468643/10^8⟩
theorem cell4207_ok : cell4207.linearCheck = true ∨ cell4207.check = true :=
  Or.inr (by decide +kernel)

def cell4208 : QuadraticCell :=
  ⟨96, ![10, 11, 28, 74, 75], ![63, 69, 171, 447, 453], 3272493/10^8, 262148386/10^8⟩
theorem cell4208_ok : cell4208.linearCheck = true ∨ cell4208.check = true :=
  Or.inl (by decide +kernel)

def cell4209 : QuadraticCell :=
  ⟨96, ![10, 11, 28, 74, 76], ![63, 69, 171, 447, 459], 3272493/10^8, 268628319/10^8⟩
theorem cell4209_ok : cell4209.linearCheck = true ∨ cell4209.check = true :=
  Or.inl (by decide +kernel)

def cell4210 : QuadraticCell :=
  ⟨96, ![10, 11, 28, 74, 77], ![63, 69, 171, 447, 465], 3272493/10^8, 275040170/10^8⟩
theorem cell4210_ok : cell4210.linearCheck = true ∨ cell4210.check = true :=
  Or.inl (by decide +kernel)

def cell4211 : QuadraticCell :=
  ⟨96, ![10, 11, 28, 75, 75], ![63, 69, 171, 453, 453], 3272493/10^8, 268673712/10^8⟩
theorem cell4211_ok : cell4211.linearCheck = true ∨ cell4211.check = true :=
  Or.inl (by decide +kernel)

def cell4212 : QuadraticCell :=
  ⟨96, ![10, 11, 28, 75, 76], ![63, 69, 171, 453, 459], 3272493/10^8, 275155266/10^8⟩
theorem cell4212_ok : cell4212.linearCheck = true ∨ cell4212.check = true :=
  Or.inl (by decide +kernel)

def cell4213 : QuadraticCell :=
  ⟨96, ![10, 11, 28, 75, 77], ![63, 69, 171, 453, 465], 3272493/10^8, 281569267/10^8⟩
theorem cell4213_ok : cell4213.linearCheck = true ∨ cell4213.check = true :=
  Or.inl (by decide +kernel)

def cell4214 : QuadraticCell :=
  ⟨96, ![10, 11, 29, 72, 72], ![63, 69, 177, 435, 435], 3272493/10^8, 223068137/10^8⟩
theorem cell4214_ok : cell4214.linearCheck = true ∨ cell4214.check = true :=
  Or.inl (by decide +kernel)

def cell4215 : QuadraticCell :=
  ⟨96, ![10, 11, 29, 72, 73], ![63, 69, 177, 435, 441], 3272493/10^8, 229604293/10^8⟩
theorem cell4215_ok : cell4215.linearCheck = true ∨ cell4215.check = true :=
  Or.inr (by decide +kernel)

def cell4216 : QuadraticCell :=
  ⟨96, ![10, 11, 29, 74, 76], ![63, 69, 177, 447, 459], 3272493/10^8, 262222987/10^8⟩
theorem cell4216_ok : cell4216.linearCheck = true ∨ cell4216.check = true :=
  Or.inl (by decide +kernel)

def cell4217 : QuadraticCell :=
  ⟨96, ![10, 11, 29, 74, 77], ![63, 69, 177, 447, 465], 3272493/10^8, 268628319/10^8⟩
theorem cell4217_ok : cell4217.linearCheck = true ∨ cell4217.check = true :=
  Or.inl (by decide +kernel)

def cell4218 : QuadraticCell :=
  ⟨96, ![10, 11, 29, 75, 75], ![63, 69, 177, 453, 453], 3272493/10^8, 262270536/10^8⟩
theorem cell4218_ok : cell4218.linearCheck = true ∨ cell4218.check = true :=
  Or.inl (by decide +kernel)

def cell4219 : QuadraticCell :=
  ⟨96, ![10, 11, 29, 75, 76], ![63, 69, 177, 453, 459], 3272493/10^8, 268747523/10^8⟩
theorem cell4219_ok : cell4219.linearCheck = true ∨ cell4219.check = true :=
  Or.inl (by decide +kernel)

def cell4220 : QuadraticCell :=
  ⟨96, ![10, 11, 29, 75, 77], ![63, 69, 177, 453, 465], 3272493/10^8, 275155266/10^8⟩
theorem cell4220_ok : cell4220.linearCheck = true ∨ cell4220.check = true :=
  Or.inl (by decide +kernel)

def cell4221 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 72, 72], ![63, 69, 183, 435, 435], 3272493/10^8, 216783280/10^8⟩
theorem cell4221_ok : cell4221.linearCheck = true ∨ cell4221.check = true :=
  Or.inl (by decide +kernel)

def cell4222 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 72, 73], ![63, 69, 183, 435, 441], 3272493/10^8, 223321808/10^8⟩
theorem cell4222_ok : cell4222.linearCheck = true ∨ cell4222.check = true :=
  Or.inl (by decide +kernel)

def cell4223 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 72, 74], ![63, 69, 183, 435, 447], 3272493/10^8, 229863503/10^8⟩
theorem cell4223_ok : cell4223.linearCheck = true ∨ cell4223.check = true :=
  Or.inr (by decide +kernel)

def part0 : List QuadraticCell := [cell3840, cell3841, cell3842, cell3843, cell3844, cell3845, cell3846, cell3847, cell3848, cell3849, cell3850, cell3851]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3840_ok
  · exact cell3841_ok
  · exact cell3842_ok
  · exact cell3843_ok
  · exact cell3844_ok
  · exact cell3845_ok
  · exact cell3846_ok
  · exact cell3847_ok
  · exact cell3848_ok
  · exact cell3849_ok
  · exact cell3850_ok
  · exact cell3851_ok

def part1 : List QuadraticCell := [cell3852, cell3853, cell3854, cell3855, cell3856, cell3857, cell3858, cell3859, cell3860, cell3861, cell3862, cell3863]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3852_ok
  · exact cell3853_ok
  · exact cell3854_ok
  · exact cell3855_ok
  · exact cell3856_ok
  · exact cell3857_ok
  · exact cell3858_ok
  · exact cell3859_ok
  · exact cell3860_ok
  · exact cell3861_ok
  · exact cell3862_ok
  · exact cell3863_ok

def part2 : List QuadraticCell := [cell3864, cell3865, cell3866, cell3867, cell3868, cell3869, cell3870, cell3871, cell3872, cell3873, cell3874, cell3875]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3864_ok
  · exact cell3865_ok
  · exact cell3866_ok
  · exact cell3867_ok
  · exact cell3868_ok
  · exact cell3869_ok
  · exact cell3870_ok
  · exact cell3871_ok
  · exact cell3872_ok
  · exact cell3873_ok
  · exact cell3874_ok
  · exact cell3875_ok

def part3 : List QuadraticCell := [cell3876, cell3877, cell3878, cell3879, cell3880, cell3881, cell3882, cell3883, cell3884, cell3885, cell3886, cell3887]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3876_ok
  · exact cell3877_ok
  · exact cell3878_ok
  · exact cell3879_ok
  · exact cell3880_ok
  · exact cell3881_ok
  · exact cell3882_ok
  · exact cell3883_ok
  · exact cell3884_ok
  · exact cell3885_ok
  · exact cell3886_ok
  · exact cell3887_ok

def part4 : List QuadraticCell := [cell3888, cell3889, cell3890, cell3891, cell3892, cell3893, cell3894, cell3895, cell3896, cell3897, cell3898, cell3899]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3888_ok
  · exact cell3889_ok
  · exact cell3890_ok
  · exact cell3891_ok
  · exact cell3892_ok
  · exact cell3893_ok
  · exact cell3894_ok
  · exact cell3895_ok
  · exact cell3896_ok
  · exact cell3897_ok
  · exact cell3898_ok
  · exact cell3899_ok

def part5 : List QuadraticCell := [cell3900, cell3901, cell3902, cell3903, cell3904, cell3905, cell3906, cell3907, cell3908, cell3909, cell3910, cell3911]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3900_ok
  · exact cell3901_ok
  · exact cell3902_ok
  · exact cell3903_ok
  · exact cell3904_ok
  · exact cell3905_ok
  · exact cell3906_ok
  · exact cell3907_ok
  · exact cell3908_ok
  · exact cell3909_ok
  · exact cell3910_ok
  · exact cell3911_ok

def part6 : List QuadraticCell := [cell3912, cell3913, cell3914, cell3915, cell3916, cell3917, cell3918, cell3919, cell3920, cell3921, cell3922, cell3923]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3912_ok
  · exact cell3913_ok
  · exact cell3914_ok
  · exact cell3915_ok
  · exact cell3916_ok
  · exact cell3917_ok
  · exact cell3918_ok
  · exact cell3919_ok
  · exact cell3920_ok
  · exact cell3921_ok
  · exact cell3922_ok
  · exact cell3923_ok

def part7 : List QuadraticCell := [cell3924, cell3925, cell3926, cell3927, cell3928, cell3929, cell3930, cell3931, cell3932, cell3933, cell3934, cell3935]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3924_ok
  · exact cell3925_ok
  · exact cell3926_ok
  · exact cell3927_ok
  · exact cell3928_ok
  · exact cell3929_ok
  · exact cell3930_ok
  · exact cell3931_ok
  · exact cell3932_ok
  · exact cell3933_ok
  · exact cell3934_ok
  · exact cell3935_ok

def part8 : List QuadraticCell := [cell3936, cell3937, cell3938, cell3939, cell3940, cell3941, cell3942, cell3943, cell3944, cell3945, cell3946, cell3947]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3936_ok
  · exact cell3937_ok
  · exact cell3938_ok
  · exact cell3939_ok
  · exact cell3940_ok
  · exact cell3941_ok
  · exact cell3942_ok
  · exact cell3943_ok
  · exact cell3944_ok
  · exact cell3945_ok
  · exact cell3946_ok
  · exact cell3947_ok

def part9 : List QuadraticCell := [cell3948, cell3949, cell3950, cell3951, cell3952, cell3953, cell3954, cell3955, cell3956, cell3957, cell3958, cell3959]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3948_ok
  · exact cell3949_ok
  · exact cell3950_ok
  · exact cell3951_ok
  · exact cell3952_ok
  · exact cell3953_ok
  · exact cell3954_ok
  · exact cell3955_ok
  · exact cell3956_ok
  · exact cell3957_ok
  · exact cell3958_ok
  · exact cell3959_ok

def part10 : List QuadraticCell := [cell3960, cell3961, cell3962, cell3963, cell3964, cell3965, cell3966, cell3967, cell3968, cell3969, cell3970, cell3971]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3960_ok
  · exact cell3961_ok
  · exact cell3962_ok
  · exact cell3963_ok
  · exact cell3964_ok
  · exact cell3965_ok
  · exact cell3966_ok
  · exact cell3967_ok
  · exact cell3968_ok
  · exact cell3969_ok
  · exact cell3970_ok
  · exact cell3971_ok

def part11 : List QuadraticCell := [cell3972, cell3973, cell3974, cell3975, cell3976, cell3977, cell3978, cell3979, cell3980, cell3981, cell3982, cell3983]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3972_ok
  · exact cell3973_ok
  · exact cell3974_ok
  · exact cell3975_ok
  · exact cell3976_ok
  · exact cell3977_ok
  · exact cell3978_ok
  · exact cell3979_ok
  · exact cell3980_ok
  · exact cell3981_ok
  · exact cell3982_ok
  · exact cell3983_ok

def part12 : List QuadraticCell := [cell3984, cell3985, cell3986, cell3987, cell3988, cell3989, cell3990, cell3991, cell3992, cell3993, cell3994, cell3995]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3984_ok
  · exact cell3985_ok
  · exact cell3986_ok
  · exact cell3987_ok
  · exact cell3988_ok
  · exact cell3989_ok
  · exact cell3990_ok
  · exact cell3991_ok
  · exact cell3992_ok
  · exact cell3993_ok
  · exact cell3994_ok
  · exact cell3995_ok

def part13 : List QuadraticCell := [cell3996, cell3997, cell3998, cell3999, cell4000, cell4001, cell4002, cell4003, cell4004, cell4005, cell4006, cell4007]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3996_ok
  · exact cell3997_ok
  · exact cell3998_ok
  · exact cell3999_ok
  · exact cell4000_ok
  · exact cell4001_ok
  · exact cell4002_ok
  · exact cell4003_ok
  · exact cell4004_ok
  · exact cell4005_ok
  · exact cell4006_ok
  · exact cell4007_ok

def part14 : List QuadraticCell := [cell4008, cell4009, cell4010, cell4011, cell4012, cell4013, cell4014, cell4015, cell4016, cell4017, cell4018, cell4019]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4008_ok
  · exact cell4009_ok
  · exact cell4010_ok
  · exact cell4011_ok
  · exact cell4012_ok
  · exact cell4013_ok
  · exact cell4014_ok
  · exact cell4015_ok
  · exact cell4016_ok
  · exact cell4017_ok
  · exact cell4018_ok
  · exact cell4019_ok

def part15 : List QuadraticCell := [cell4020, cell4021, cell4022, cell4023, cell4024, cell4025, cell4026, cell4027, cell4028, cell4029, cell4030, cell4031]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4020_ok
  · exact cell4021_ok
  · exact cell4022_ok
  · exact cell4023_ok
  · exact cell4024_ok
  · exact cell4025_ok
  · exact cell4026_ok
  · exact cell4027_ok
  · exact cell4028_ok
  · exact cell4029_ok
  · exact cell4030_ok
  · exact cell4031_ok

def part16 : List QuadraticCell := [cell4032, cell4033, cell4034, cell4035, cell4036, cell4037, cell4038, cell4039, cell4040, cell4041, cell4042, cell4043]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4032_ok
  · exact cell4033_ok
  · exact cell4034_ok
  · exact cell4035_ok
  · exact cell4036_ok
  · exact cell4037_ok
  · exact cell4038_ok
  · exact cell4039_ok
  · exact cell4040_ok
  · exact cell4041_ok
  · exact cell4042_ok
  · exact cell4043_ok

def part17 : List QuadraticCell := [cell4044, cell4045, cell4046, cell4047, cell4048, cell4049, cell4050, cell4051, cell4052, cell4053, cell4054, cell4055]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4044_ok
  · exact cell4045_ok
  · exact cell4046_ok
  · exact cell4047_ok
  · exact cell4048_ok
  · exact cell4049_ok
  · exact cell4050_ok
  · exact cell4051_ok
  · exact cell4052_ok
  · exact cell4053_ok
  · exact cell4054_ok
  · exact cell4055_ok

def part18 : List QuadraticCell := [cell4056, cell4057, cell4058, cell4059, cell4060, cell4061, cell4062, cell4063, cell4064, cell4065, cell4066, cell4067]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4056_ok
  · exact cell4057_ok
  · exact cell4058_ok
  · exact cell4059_ok
  · exact cell4060_ok
  · exact cell4061_ok
  · exact cell4062_ok
  · exact cell4063_ok
  · exact cell4064_ok
  · exact cell4065_ok
  · exact cell4066_ok
  · exact cell4067_ok

def part19 : List QuadraticCell := [cell4068, cell4069, cell4070, cell4071, cell4072, cell4073, cell4074, cell4075, cell4076, cell4077, cell4078, cell4079]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4068_ok
  · exact cell4069_ok
  · exact cell4070_ok
  · exact cell4071_ok
  · exact cell4072_ok
  · exact cell4073_ok
  · exact cell4074_ok
  · exact cell4075_ok
  · exact cell4076_ok
  · exact cell4077_ok
  · exact cell4078_ok
  · exact cell4079_ok

def part20 : List QuadraticCell := [cell4080, cell4081, cell4082, cell4083, cell4084, cell4085, cell4086, cell4087, cell4088, cell4089, cell4090, cell4091]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4080_ok
  · exact cell4081_ok
  · exact cell4082_ok
  · exact cell4083_ok
  · exact cell4084_ok
  · exact cell4085_ok
  · exact cell4086_ok
  · exact cell4087_ok
  · exact cell4088_ok
  · exact cell4089_ok
  · exact cell4090_ok
  · exact cell4091_ok

def part21 : List QuadraticCell := [cell4092, cell4093, cell4094, cell4095, cell4096, cell4097, cell4098, cell4099, cell4100, cell4101, cell4102, cell4103]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4092_ok
  · exact cell4093_ok
  · exact cell4094_ok
  · exact cell4095_ok
  · exact cell4096_ok
  · exact cell4097_ok
  · exact cell4098_ok
  · exact cell4099_ok
  · exact cell4100_ok
  · exact cell4101_ok
  · exact cell4102_ok
  · exact cell4103_ok

def part22 : List QuadraticCell := [cell4104, cell4105, cell4106, cell4107, cell4108, cell4109, cell4110, cell4111, cell4112, cell4113, cell4114, cell4115]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4104_ok
  · exact cell4105_ok
  · exact cell4106_ok
  · exact cell4107_ok
  · exact cell4108_ok
  · exact cell4109_ok
  · exact cell4110_ok
  · exact cell4111_ok
  · exact cell4112_ok
  · exact cell4113_ok
  · exact cell4114_ok
  · exact cell4115_ok

def part23 : List QuadraticCell := [cell4116, cell4117, cell4118, cell4119, cell4120, cell4121, cell4122, cell4123, cell4124, cell4125, cell4126, cell4127]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4116_ok
  · exact cell4117_ok
  · exact cell4118_ok
  · exact cell4119_ok
  · exact cell4120_ok
  · exact cell4121_ok
  · exact cell4122_ok
  · exact cell4123_ok
  · exact cell4124_ok
  · exact cell4125_ok
  · exact cell4126_ok
  · exact cell4127_ok

def part24 : List QuadraticCell := [cell4128, cell4129, cell4130, cell4131, cell4132, cell4133, cell4134, cell4135, cell4136, cell4137, cell4138, cell4139]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4128_ok
  · exact cell4129_ok
  · exact cell4130_ok
  · exact cell4131_ok
  · exact cell4132_ok
  · exact cell4133_ok
  · exact cell4134_ok
  · exact cell4135_ok
  · exact cell4136_ok
  · exact cell4137_ok
  · exact cell4138_ok
  · exact cell4139_ok

def part25 : List QuadraticCell := [cell4140, cell4141, cell4142, cell4143, cell4144, cell4145, cell4146, cell4147, cell4148, cell4149, cell4150, cell4151]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4140_ok
  · exact cell4141_ok
  · exact cell4142_ok
  · exact cell4143_ok
  · exact cell4144_ok
  · exact cell4145_ok
  · exact cell4146_ok
  · exact cell4147_ok
  · exact cell4148_ok
  · exact cell4149_ok
  · exact cell4150_ok
  · exact cell4151_ok

def part26 : List QuadraticCell := [cell4152, cell4153, cell4154, cell4155, cell4156, cell4157, cell4158, cell4159, cell4160, cell4161, cell4162, cell4163]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4152_ok
  · exact cell4153_ok
  · exact cell4154_ok
  · exact cell4155_ok
  · exact cell4156_ok
  · exact cell4157_ok
  · exact cell4158_ok
  · exact cell4159_ok
  · exact cell4160_ok
  · exact cell4161_ok
  · exact cell4162_ok
  · exact cell4163_ok

def part27 : List QuadraticCell := [cell4164, cell4165, cell4166, cell4167, cell4168, cell4169, cell4170, cell4171, cell4172, cell4173, cell4174, cell4175]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4164_ok
  · exact cell4165_ok
  · exact cell4166_ok
  · exact cell4167_ok
  · exact cell4168_ok
  · exact cell4169_ok
  · exact cell4170_ok
  · exact cell4171_ok
  · exact cell4172_ok
  · exact cell4173_ok
  · exact cell4174_ok
  · exact cell4175_ok

def part28 : List QuadraticCell := [cell4176, cell4177, cell4178, cell4179, cell4180, cell4181, cell4182, cell4183, cell4184, cell4185, cell4186, cell4187]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4176_ok
  · exact cell4177_ok
  · exact cell4178_ok
  · exact cell4179_ok
  · exact cell4180_ok
  · exact cell4181_ok
  · exact cell4182_ok
  · exact cell4183_ok
  · exact cell4184_ok
  · exact cell4185_ok
  · exact cell4186_ok
  · exact cell4187_ok

def part29 : List QuadraticCell := [cell4188, cell4189, cell4190, cell4191, cell4192, cell4193, cell4194, cell4195, cell4196, cell4197, cell4198, cell4199]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4188_ok
  · exact cell4189_ok
  · exact cell4190_ok
  · exact cell4191_ok
  · exact cell4192_ok
  · exact cell4193_ok
  · exact cell4194_ok
  · exact cell4195_ok
  · exact cell4196_ok
  · exact cell4197_ok
  · exact cell4198_ok
  · exact cell4199_ok

def part30 : List QuadraticCell := [cell4200, cell4201, cell4202, cell4203, cell4204, cell4205, cell4206, cell4207, cell4208, cell4209, cell4210, cell4211]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4200_ok
  · exact cell4201_ok
  · exact cell4202_ok
  · exact cell4203_ok
  · exact cell4204_ok
  · exact cell4205_ok
  · exact cell4206_ok
  · exact cell4207_ok
  · exact cell4208_ok
  · exact cell4209_ok
  · exact cell4210_ok
  · exact cell4211_ok

def part31 : List QuadraticCell := [cell4212, cell4213, cell4214, cell4215, cell4216, cell4217, cell4218, cell4219, cell4220, cell4221, cell4222, cell4223]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4212_ok
  · exact cell4213_ok
  · exact cell4214_ok
  · exact cell4215_ok
  · exact cell4216_ok
  · exact cell4217_ok
  · exact cell4218_ok
  · exact cell4219_ok
  · exact cell4220_ok
  · exact cell4221_ok
  · exact cell4222_ok
  · exact cell4223_ok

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
end Profiles96_3840_4224
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles96_3840_4224.all_physical
