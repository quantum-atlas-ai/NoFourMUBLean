module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003ProjectedProductFourthData
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.Fourth
open RoundedCrossProduct
open NormalGram.Seed0 (length)
theorem product_bound (x : Fin 256 → ℝ) : length ((QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0 * RoundedGramCertificate.realMatrix QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListRawFourth.cert.toCert.numerator 1048576 - RoundedGramCertificate.realMatrix QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListProjectedFourth.cert.toCert.numerator 1048576)*ᵥx) ≤ (((21/1000000):ℚ):ℝ)*length x := by
  rw [←raw_binding]
  unfold QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.W0
  apply rounded_product_bound_rat QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.rows cols QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate.Seed0003.ListProjectedFourth.cert.toCert.numerator QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.lengths cols_length (d:=QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.LeftExact.scale) (e:=1048576) (by decide +kernel) (by decide +kernel) ((21/1000000):ℚ) (by norm_num) x
  simp only [mass_binding]
  simpa only [← mul_assoc,Int.cast_ofNat] using mass_check
#print axioms product_bound
run_cmd do
  for n in [``cols_match,``raw_binding,``product_bound] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct.Seed0003.Fourth
