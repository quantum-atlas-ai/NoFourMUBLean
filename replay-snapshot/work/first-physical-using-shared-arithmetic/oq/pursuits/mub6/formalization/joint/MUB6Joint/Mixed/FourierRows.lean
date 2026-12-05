import MUB6Joint.Mixed.Core
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier
open NoFourMUBs.SeedAtlas

/-- Fill the atlas at the published Fourier indices and retain each other original Stage C seed. -/
noncomputable def atlasRows {n : ℕ} (ids : Fin n → Fin 2775) (fourier : Fin n → Mixed.SeedBallCert)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) (j : Fin 2775) :
    Mixed.SeedBallCert := by
  classical
  exact if hit : j ∈ Set.range ids then fourier (Classical.choose hit)
        else Mixed.SeedBallCert.ofOriginal (other j hit)

/-- At every listed source index the assembled atlas uses the corresponding Fourier certificate. -/
theorem atlasRows_hit {n : ℕ} (ids : Fin n → Fin 2775) (unique : Function.Injective ids)
    (fourier : Fin n → Mixed.SeedBallCert)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) (i : Fin n) :
    atlasRows ids fourier other (ids i) = fourier i := by
  classical
  have hit : ids i ∈ Set.range ids := ⟨i, rfl⟩
  rw [atlasRows, dite_eq_left hit, unique (Classical.choose_spec hit)]

/-- At each complementary index the assembled atlas uses that source's original Stage C certificate. -/
theorem atlasRows_miss {n : ℕ} (ids : Fin n → Fin 2775) (fourier : Fin n → Mixed.SeedBallCert)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert) (j : Fin 2775) (h : j ∉ Set.range ids) :
    atlasRows ids fourier other j = Mixed.SeedBallCert.ofOriginal (other j h) := by
  classical
  rw [atlasRows, dite_eq_right h]

run_cmd do
  for decl in #[``atlasRows_hit, ``atlasRows_miss] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier
