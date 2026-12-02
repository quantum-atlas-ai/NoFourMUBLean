module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! The F6-012 edge's stored binary radius and the two actual Fourier phase conventions.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.FourierAtlasRadius

abbrev Index := Fin 3 ⊕ Fin 3
abbrev Phase := Matrix Index Index ℝ

/-- The hexadecimal input 0x1.6666666666666p-3 as an exact dyadic real. -/
noncomputable def radius : ℝ := 3152519739159347 / 18014398509481984

theorem margin : 7/40 - radius = (1 / 90071992547409920 : ℝ) := by norm_num [radius]

def checkerIndex : Index → Nat
  | .inl i => i.val
  | .inr i => i.val + 3

def edgeIndex : Index → Nat
  | .inl i => i.val
  | .inr i => 3 + i.val

noncomputable def checkerPhase : Phase :=
  fun i j => 2*Real.pi*((checkerIndex i*checkerIndex j % 6 : ℕ) : ℝ)/6

noncomputable def edgePhase : Phase :=
  Matrix.of fun i j => Real.pi*((edgeIndex i*edgeIndex j % 6 : ℕ) : ℝ)/3

theorem phase_eq : checkerPhase = edgePhase := by
  have index (i : Index) : checkerIndex i = edgeIndex i := by
    cases i with
    | inl _ => rfl
    | inr j => exact Nat.add_comm j.val 3
  ext i j
  change 2*Real.pi*((checkerIndex i*checkerIndex j % 6 : ℕ) : ℝ)/6 =
    Real.pi*((edgeIndex i*edgeIndex j % 6 : ℕ) : ℝ)/3
  rw [index i,index j]
  ring

theorem zero_winding : (2*Real.pi) • (0 : Matrix Index Index ℤ).map (Int.cast : ℤ → ℝ) = 0 := by
  ext i j
  simp

/-- Specialize a phase-form exclusion at rational radius 7/40 to the binary
edge radius, using the actual order and a horizontal displacement. -/
theorem at_edge (magnitude : Phase → ℝ) (project : Phase → Phase) (predicate : Phase → Prop)
    (certificate : ∀ Q, magnitude (project (Q - checkerPhase)) ≤ 7/40 → predicate Q)
    (δ : Phase) (fixed : project δ = δ) (small : magnitude δ ≤ radius) :
    predicate (edgePhase + δ) := by
  apply certificate
  have delta : edgePhase + δ - checkerPhase = δ := by rw [phase_eq]; abel
  rw [delta,fixed]
  exact small.trans (by norm_num [radius])

#print axioms at_edge
run_cmd do
  for a in ← Lean.collectAxioms ``at_edge do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom: {a}"
end QatlibOpenQuestions.MUB6.FourierAtlasRadius
