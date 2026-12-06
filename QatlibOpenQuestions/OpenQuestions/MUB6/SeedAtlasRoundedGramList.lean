module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRoundedGramCertificate
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate

/-- The arithmetic of a dot product is performed on actual list literals,
not by repeated indexing into a long vector. -/
def listDot (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum

theorem listDot_eq {n : ℕ} (a b : List ℤ) (ha : a.length = n)
    (hb : b.length = n) :
    (∑ k : Fin n, a.getD k.val 0 * b.getD k.val 0) = listDot a b := by
  induction n generalizing a b with
  | zero =>
    simp only [List.length_eq_zero_iff] at ha hb
    subst a b
    simp [listDot]
  | succ n ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at ha hb
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
          listDot, List.zipWith_cons_cons, List.sum_cons]
        exact congrArg (fun t : ℤ => x*y+t) (ih xs ys ha hb)

structure ListCertificate (m n : ℕ) where
  numeratorRows : Fin m → List ℤ
  factorRows : Fin m → List ℤ
  denominator : ℤ
  s : ℚ
  c : ℚ
  δ : ℚ

def ListCertificate.toCert {m n : ℕ} (b : ListCertificate m n) : Certificate m n :=
  ⟨fun i j => (b.numeratorRows i).getD j.val 0,
   fun i j => (b.factorRows i).getD j.val 0,
   b.denominator,b.s,b.c,b.δ⟩

def ListCertificate.rowLengths {m n : ℕ} (b : ListCertificate m n) : Prop :=
  (∀ i, (b.numeratorRows i).length = n) ∧ (∀ i, (b.factorRows i).length = m)

instance {m n : ℕ} (b : ListCertificate m n) : Decidable b.rowLengths := by
  unfold ListCertificate.rowLengths
  infer_instance

def ListCertificate.fastDefect {m n : ℕ} (b : ListCertificate m n)
    (i j : Fin m) : ℚ :=
  ((listDot (b.numeratorRows i) (b.numeratorRows j) +
    listDot (b.factorRows i) (b.factorRows j) : ℤ) : ℚ) /
    (b.denominator:ℚ)^2 - (if i=j then b.s^2 else 0)

def ListCertificate.entryCheck {m n : ℕ} (b : ListCertificate m n)
    (i j : Fin m) : Prop := |b.fastDefect i j| ≤ b.δ

instance {m n : ℕ} (b : ListCertificate m n) (i j : Fin m) :
    Decidable (b.entryCheck i j) := by
  unfold ListCertificate.entryCheck
  infer_instance

theorem ListCertificate.defect_eq {m n : ℕ} (b : ListCertificate m n)
    (h : b.rowLengths) (i j : Fin m) :
    b.toCert.defect i j = b.fastDefect i j := by
  change (((∑ k : Fin n, (b.numeratorRows i).getD k.val 0 *
    (b.numeratorRows j).getD k.val 0) +
    (∑ k : Fin m, (b.factorRows i).getD k.val 0 *
    (b.factorRows j).getD k.val 0) : ℤ):ℚ) /
    (b.denominator:ℚ)^2 - (if i=j then b.s^2 else 0) = b.fastDefect i j
  rw [listDot_eq _ _ (h.1 i) (h.1 j), listDot_eq _ _ (h.2 i) (h.2 j)]
  rfl

theorem ListCertificate.checked {m n : ℕ} (b : ListCertificate m n)
    (h : b.rowLengths) (entries : ∀ i j, b.entryCheck i j) :
    ∀ i j, b.toCert.entryCheck i j := by
  intro i j
  change |b.toCert.defect i j| ≤ b.δ
  rw [b.defect_eq h]
  exact entries i j

#print axioms ListCertificate.checked
run_cmd do
  for ax in ← Lean.collectAxioms ``ListCertificate.checked do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate
