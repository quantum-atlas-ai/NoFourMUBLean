import KernelAtlas.X.SC175.UpperPairs.IndependentRows
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped BigOperators
noncomputable section
namespace NoFourMUBs.KernelAtlas.CachedJoint
open NoFourMUBs.KernelAtlas
local notation "I6" => Sum (Fin 3) (Fin 3)

structure LabelData where
  nodes : Bool
  n : I6 → Nat
  sq : I6 → Nat
  j : I6 → I6 → ZP
  r : I6 → I6 → ZP
  b : I6 → Fin 4 → ZP

def labelData (tb : Tab) (c : Cfg) (t : T2Cfg) (L : Lab) : LabelData :=
  ⟨labNodesB tb c L, NN c (lacc tb c L), SqN c (lacc tb c L),
    JtZ c (lacc tb c L) (lrow tb c L), RtZ c (lacc tb c L) (lrow tb c L),
    fun i k => BtZ c t (lacc tb c L) (lrow tb c L) i k⟩

structure Packed where
  nodes : Bool
  n : List Nat
  sq : List Nat
  j : List (List ZP)
  r : List (List ZP)
  b : List (List ZP)
  deriving DecidableEq

def six {α : Type} (f : I6 → α) : List α :=
  [f (.inl 0), f (.inl 1), f (.inl 2), f (.inr 0), f (.inr 1), f (.inr 2)]

def four {α : Type} (f : Fin 4 → α) : List α := [f 0,f 1,f 2,f 3]

def pack (d : LabelData) : Packed :=
  ⟨d.nodes,six d.n,six d.sq,six (fun i => six (d.j i)),
    six (fun i => six (d.r i)), six (fun i => four (d.b i))⟩

def unpack (d : Packed) : LabelData :=
  ⟨d.nodes,fun i => d.n.getD (idx i) 0,fun i => d.sq.getD (idx i) 0,
    fun i j => (d.j.getD (idx i) []).getD (idx j) (0,0),
    fun i j => (d.r.getD (idx i) []).getD (idx j) (0,0),
    fun i k => (d.b.getD (idx i) []).getD k (0,0)⟩

private theorem six_get {α : Type} (f : I6 → α) (i : I6) (default : α) :
    (six f).getD (idx i) default = f i := by
  rcases i with i|i
  · refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun l => Fin.elim0 l) k
        rfl
  · refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun l => Fin.elim0 l) k
        rfl

private theorem four_get {α : Type} (f : Fin 4 → α) (i : Fin 4) (default : α) :
    (four f).getD i default = f i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun l => ?_) k
      · rfl
      · refine Fin.cases ?_ (fun m => Fin.elim0 m) l
        rfl

theorem unpack_pack (d : LabelData) : unpack (pack d) = d := by
  cases d
  simp only [unpack,pack,six_get,four_get]

section label


variable (c : Cfg) (t : T2Cfg) (d : LabelData) (y : I6 → ZP)

def jSp (i : I6) : ℕ := Nat.add (d.sq i) t.eZ

def lGJ (j : I6) : ZP := sum6Z fun i => zmul (y i) (d.j i j)
def lGR (j : I6) : ZP := sum6Z fun i => zmul (y i) (d.r i j)
def lBk (k : Fin 4) : ZP := sum6Z fun i => zmul (y i) (d.b i k)
def lNX : ℕ := sum6N fun i => Nat.mul (Nat.mul (zabs (y i)) (zabs (y i)))
  (sum6N fun j => Nat.mul (zabs (d.j i j)) (zabs (d.j i j)))
def lGX : ℕ := max6N fun j => Nat.add (Nat.mul (zabs (lGR d y j)) (zabs (lGR d y j)))
  (Nat.mul (zabs (lGJ d y j)) (zabs (lGJ d y j)))
def lSX : ℕ := sum6N fun i => Nat.mul (Nat.mul (zabs (y i)) (zabs (y i))) (Nat.mul (jSp t d i) (jSp t d i))
def lSY1 : ℕ := sum6N fun i => Nat.mul (zabs (y i)) (jSp t d i)
def lSYinf : ℕ := max6N fun i => Nat.mul (zabs (y i)) (jSp t d i)
def lY1 : ℕ := sum6N fun i => zabs (y i)
def lYinf : ℕ := max6N fun i => zabs (y i)
def lC : ℤ := zv (sum6Z fun i => zmul (y i) (d.n i, c.six))

/-- The square-root checks of one label. -/
def lOK : Bool :=
  all6 (fun i => Nat.ble (d.n i) (Nat.mul (d.sq i) (d.sq i))) &&
    Nat.ble (lNX d y) (Nat.mul (isqU (lNX d y)) (isqU (lNX d y))) &&
    Nat.ble (lGX d y) (Nat.mul (isqU (lGX d y)) (isqU (lGX d y))) &&
    Nat.ble (lSX t d y) (Nat.mul (isqU (lSX t d y)) (isqU (lSX t d y)))


end label
section physicalPair


variable (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ) (A B : Lab) (a b : LabelData) (h : ℕ)

/-- The rational ball terms of one label. -/
def lEB (L : Lab) (d : LabelData) (y : I6 → ZP) : ℚ :=
  EBqQ pq tq c.Z ((6 + pq.E) * pq.eps1 + pq.E) (labS L) (isqU (lNX d y))
    (isqU (lGX d y)) (lY1 y) (lYinf y) (isqU (lSX t d y))
    (lSY1 t d y) (lSYinf t d y)

def jGJA (j : I6) : ℤ := zv (lGJ a (jy0 h) j)
def jGJB (j : I6) : ℤ := zv (lGJ b (jy1 h) j)
def jUX : ℤ := ∑ k : Fin 4, (zv (lBk a (jy0 h) k) +
  zv (lBk b (jy1 h) k)) ^ 2

/-- The common checks of both edge types. -/
def jCommon : Bool :=
  a.nodes && b.nodes &&
  lOK t a (jy0 h) && lOK t b (jy1 h) &&
  decide (jUX a b h ≤ (isqU (jUX a b h).toNat : ℤ) ^ 2)

/-- `6Z²(D^T y_e)_j` for the O test: `6Z (ye₂ Re q_j − ye₁ Im q_j)`. -/
def jDO (j : I6) : ℤ := 6 * c.Z * (zv (jy h 13) * (pq_ tb A B j).1 - zv (jy h 12) * (pq_ tb A B j).2)

def jVXA (D : I6 → ℤ) : ℤ := ∑ j, (-jGJA a h j + D j) ^ 2
def jVXB (D : I6 → ℤ) : ℤ := ∑ j, (-jGJB b h j - D j) ^ 2

/-- The rational right-hand side shared by both types, with the pair error `dE` and edge term `EE`. -/
def jRhs (VNA VNB : ℕ) (dE EE : ℚ) : ℚ :=
  let eW := (6 + pq.E) * pq.eps1 + pq.E
  let Z : ℚ := c.Z
  let sa := labS A
  let sb := labS B
  let Y1A : ℚ := lY1 (jy0 h)
  let Y1B : ℚ := lY1 (jy1 h)
  4 * pq.pihi * sa * VNA + 4 * pq.s6hi * pq.pihi * sa * Z ^ 2 * (eW * Y1A + 6 * dE) + lEB c pq t tq A a (jy0 h) +
  4 * pq.pihi * sb * VNB + 4 * pq.s6hi * pq.pihi * sb * Z ^ 2 * (eW * Y1B + 6 * dE) + lEB c pq t tq B b (jy1 h) +
  4 * pq.pihi * tq.rHbar * (isqU (jUX a b h).toNat : ℚ) / tq.DT +
  8 * pq.pihi * tq.rHbar * tq.tcol * eW * Z ^ 2 * (Y1A + Y1B) + EE

/-- **The joint O test** of the ordered pair `(A, B)`. -/
def jointOB : Bool :=
  let D := jDO tb c A B h
  let ye1 := zv (jy h 12)
  let ye2 := zv (jy h 13)
  let Z : ℚ := c.Z
  let yX : ℕ := Nat.add (Nat.mul (zabs (jy h 12)) (zabs (jy h 12))) (Nat.mul (zabs (jy h 13)) (zabs (jy h 13)))
  let eU : ℚ := tb.epsU
  let yL1 : ℚ := (zabs (jy h 12) : ℚ) + zabs (jy h 13)
  jCommon t a b h &&
  decide (jVXA a h D ≤ (isqU (jVXA a h D).toNat : ℤ) ^ 2) &&
  decide (jVXB b h D ≤ (isqU (jVXB b h D).toNat : ℤ) ^ 2) &&
  Nat.ble yX (Nat.mul (isqU yX) (isqU yX)) &&
  decide (jRhs c pq t tq A B a b h (isqU (jVXA a h D).toNat) (isqU (jVXB b h D).toNat) (yL1 * eU)
      (24 * pq.pihi ^ 2 * Z ^ 2 * (labS A + labS B) ^ 2 * (isqU yX : ℚ)) <
    (|lC c a (jy0 h) + lC c b (jy1 h) + 12 * c.Z * (ye1 * (pQ tb A B).1 + ye2 * (pQ tb A B).2)| : ℚ) -
      (((lY1 (jy0 h) : ℚ) + lY1 (jy1 h)) * (pq.E * (12 + pq.E)) * Z ^ 2 + 72 * Z ^ 2 * eU * yL1))

/-- `6Z²(y_e D_U)_j` for the U test: `−ye Im(conj(Q) q_j)`. -/
def jDU (j : I6) : ℤ := -zv (jy h 12) * ((pQ tb A B).1 * (pq_ tb A B j).2 - (pQ tb A B).2 * (pq_ tb A B j).1)

/-- **The joint U test** of the ordered pair `(A, B)`. -/
def jointUB : Bool :=
  let D := jDU tb A B h
  let ye := zv (jy h 12)
  let Z : ℚ := c.Z
  let Q2 : ℤ := (pQ tb A B).1 ^ 2 + (pQ tb A B).2 ^ 2
  let QN := isqU Q2.toNat
  let eU : ℚ := tb.epsU
  let ya : ℚ := (zabs (jy h 12) : ℚ)
  jCommon t a b h &&
  decide (jVXA a h D ≤ (isqU (jVXA a h D).toNat : ℤ) ^ 2) &&
  decide (jVXB b h D ≤ (isqU (jVXB b h D).toNat : ℤ) ^ 2) &&
  decide (Q2 ≤ (QN : ℤ) ^ 2) &&
  decide (jRhs c pq t tq A B a b h (isqU (jVXA a h D).toNat) (isqU (jVXB b h D).toNat)
      (ya * ((12 + 6 * eU) * eU) / 6)
      (24 * pq.pihi ^ 2 * Z ^ 2 * (labS A + labS B) ^ 2 * (1 + ((QN : ℚ) / Z + 6 * eU) / 6) * ya) <
    (|lC c a (jy0 h) + lC c b (jy1 h) + ye * (Q2 - 6 * c.Z ^ 2)| : ℚ) -
      (((lY1 (jy0 h) : ℚ) + lY1 (jy1 h)) * (pq.E * (12 + pq.E)) * Z ^ 2 + ya * Z ^ 2 * (6 * eU * (12 + 6 * eU))))


end physicalPair

/-- Both cached checks are definitionally the original exact tests when the
cache is populated from the original label expressions. -/
theorem jointO_eq (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ) (A B : Lab) (h : Nat) :
    jointOB tb c pq t tq A B (labelData tb c t A) (labelData tb c t B) h =
      NoFourMUBs.KernelAtlas.jointOB tb c pq t tq A B h := by rfl

theorem jointU_eq (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ) (A B : Lab) (h : Nat) :
    jointUB tb c pq t tq A B (labelData tb c t A) (labelData tb c t B) h =
      NoFourMUBs.KernelAtlas.jointUB tb c pq t tq A B h := by rfl

def rowDecision (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ)
    (labs : List Lab) (data : Nat → Packed) (keepO keepU i j o u : Nat) : Bool :=
  let A := labs.getD i labD
  let B := labs.getD j labD
  let a := unpack (data i)
  let b := unpack (data j)
  ((keepO.testBit j || edgeOB tb pq A B || jointOB tb c pq t tq A B a b o) &&
   (keepU.testBit j || edgeUB tb pq A B || jointUB tb c pq t tq A B a b u))

theorem rowDecision_eq (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ)
    (labs : List Lab) (data : Nat → Packed) (keepO keepU i j o u : Nat)
    (hi : data i = pack (labelData tb c t (labs.getD i labD)))
    (hj : data j = pack (labelData tb c t (labs.getD j labD))) :
    rowDecision tb c pq t tq labs data keepO keepU i j o u =
      NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.rowDecision tb c pq t tq labs keepO keepU i j o u := by
  simp only [rowDecision,hi,hj,unpack_pack,jointO_eq,jointU_eq,
    NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.rowDecision]

#print axioms rowDecision_eq
run_cmd do
  for d in [``unpack_pack,``jointO_eq,``jointU_eq,``rowDecision_eq] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.CachedJoint
