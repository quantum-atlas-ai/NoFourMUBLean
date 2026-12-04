module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierNormalSpectrum
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-! Exact coefficients of the ordered physical Fourier row pairs.
oq_supports: mub6
-/
@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace QatlibOpenQuestions.MUB6.FourierEdgeGram
open FourierNormalSpectrum

/-- The integer residue used by the released Fourier phase matrix. -/
def residue (a c : Fin 6) : Fin 6 := ⟨(a.val * c.val) % 6, Nat.mod_lt _ (by decide)⟩

/-- The two integer coefficients of the relative Fourier phase, with denominators four. -/
def rc (a b j : Fin 6) : ℤ :=
  let u := residue a j
  let v := residue b j
  waves 1 u * waves 1 v + 3 * waves 2 u * waves 2 v

/-- The imaginary part of the relative Fourier phase, before scaling by sqrt(3)/4. -/
def ic (a b j : Fin 6) : ℤ :=
  let u := residue a j
  let v := residue b j
  waves 2 u * waves 1 v - waves 1 u * waves 2 v

/-- The coefficient of the selected phase row in a row difference. -/
def row_sign (a b i : Fin 6) : ℤ :=
  (if a = i then 1 else 0) - (if b = i then 1 else 0)

/-- The real phase coefficient for one input coordinate of a row pair. -/
def realCoeff (a b : Fin 6) (p : Index) : ℤ := row_sign a b p.1 * rc a b p.2
/-- The imaginary phase coefficient for one input coordinate of a row pair. -/
def imagCoeff (a b : Fin 6) (p : Index) : ℤ := row_sign a b p.1 * ic a b p.2

/-- Integer Gram form of all ordered row pairs, before removing the denominator sixteen. -/
def pairCoeff (a b : Fin 6) (p q : Index) : ℤ :=
  realCoeff a b p * realCoeff a b q + 3 * imagCoeff a b p * imagCoeff a b q

private def gramRow (a : Fin 6) : Prop :=
  ∀ j k l : Fin 6, (∑ i, ∑ b, pairCoeff i b (a,j) (k,l)) = 16 * gram (a,j) (k,l)

private instance (a : Fin 6) : Decidable (gramRow a) := by
  unfold gramRow
  infer_instance

private theorem gramRow0 : gramRow 0 := by decide +kernel
private theorem gramRow1 : gramRow 1 := by decide +kernel
private theorem gramRow2 : gramRow 2 := by decide +kernel
private theorem gramRow3 : gramRow 3 := by decide +kernel
private theorem gramRow4 : gramRow 4 := by decide +kernel
private theorem gramRow5 : gramRow 5 := by decide +kernel

/-- The ordered physical Gram coefficient equals sixteen times the Fourier spectrum entry. -/
theorem coefficient (p q : Index) :
    (∑ a, ∑ b, pairCoeff a b p q) = 16 * gram p q := by
  obtain ⟨a,j⟩ := p
  fin_cases a
  · exact gramRow0 j q.1 q.2
  · exact gramRow1 j q.1 q.2
  · exact gramRow2 j q.1 q.2
  · exact gramRow3 j q.1 q.2
  · exact gramRow4 j q.1 q.2
  · exact gramRow5 j q.1 q.2

#print axioms coefficient
run_cmd do
  for ax in ← Lean.collectAxioms ``coefficient do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.FourierEdgeGram
