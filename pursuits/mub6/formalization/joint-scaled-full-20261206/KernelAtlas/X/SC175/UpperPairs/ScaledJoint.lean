import KernelAtlas.X.SC175.UpperPairs.CachedJoint
import KernelAtlas.X.SC175.UpperPairs.ScaledBall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.ScaledJoint

open NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.CachedJoint (LabelData Packed unpack)
open NoFourMUBs.KernelAtlas.ScaledJoint (BallCoeffs BallValid ebInt_eq)

local notation "I6" => Sum (Fin 3) (Fin 3)

noncomputable section

/-!
### Exact integer coefficient interface

`BallValid` binds all eleven label-radius factors.  The pair and common rows
bind every remaining factor separately.  The common `Y1` and pair `Oy`/`Uy`
coefficients include the original right-hand correction, so the integer left
hand side is literally `D*(jRhs + correction)` after clearing the denominator.
-/

structure LabelCoeffs where
  ball : BallCoeffs

structure PairCoeffs where
  Oy : ℤ
  Ox : ℤ
  Uy : ℤ
  UQNy : ℤ

structure CommonCoeffs where
  UX : ℤ
  Y1 : ℤ

def LabelValid (D : ℤ) (pq : ParQ) (tq : TParQ) (Z eW s : ℚ)
    (k : LabelCoeffs) : Prop :=
  BallValid D pq tq Z eW s k.ball

def PairValid (D : ℤ) (pq : ParQ) (tb : Tab) (Z sSum : ℚ)
    (k : PairCoeffs) : Prop :=
  (k.Oy : ℚ) = D *
    (24 * pq.s6hi * pq.pihi * sSum * Z ^ 2 * tb.epsU + 72 * Z ^ 2 * tb.epsU) ∧
  (k.Ox : ℚ) = D * (24 * pq.pihi ^ 2 * Z ^ 2 * sSum ^ 2) ∧
  (k.Uy : ℚ) = D *
    (24 * pq.s6hi * pq.pihi * sSum * Z ^ 2 * ((12 + 6 * tb.epsU) * tb.epsU / 6) +
      6 * Z ^ 2 * tb.epsU * (12 + 6 * tb.epsU) +
      24 * pq.pihi ^ 2 * Z ^ 2 * sSum ^ 2 * (1 + tb.epsU)) ∧
  (k.UQNy : ℚ) = D * (4 * pq.pihi ^ 2 * Z * sSum ^ 2)

def CommonValid (D : ℤ) (pq : ParQ) (tq : TParQ) (Z eW : ℚ)
    (k : CommonCoeffs) : Prop :=
  (k.UX : ℚ) = D * (4 * pq.pihi * tq.rHbar / tq.DT) ∧
  (k.Y1 : ℚ) = D *
    (8 * pq.pihi * tq.rHbar * tq.tcol * eW * Z ^ 2 +
      pq.E * (12 + pq.E) * Z ^ 2)

instance (D : ℤ) (pq : ParQ) (tq : TParQ) (Z eW s : ℚ) (k : LabelCoeffs) :
    Decidable (LabelValid D pq tq Z eW s k) := by
  unfold LabelValid; infer_instance

instance (D : ℤ) (pq : ParQ) (tb : Tab) (Z sSum : ℚ) (k : PairCoeffs) :
    Decidable (PairValid D pq tb Z sSum k) := by
  unfold PairValid; infer_instance

instance (D : ℤ) (pq : ParQ) (tq : TParQ) (Z eW : ℚ) (k : CommonCoeffs) :
    Decidable (CommonValid D pq tq Z eW k) := by
  unfold CommonValid; infer_instance

/-!
### Exact scaled joint decisions

The integer formula below is the shared-denominator form emitted by the Python
exporter.  In particular, the three `min` branches remain integer `min`s and
are transported by `ScaledJoint.ebInt_eq`.
-/

section decision

variable (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ)
variable (A B : Lab) (a b : LabelData) (h : ℕ)

def labelInt (t : T2Cfg) (k : LabelCoeffs) (d : LabelData) (y : I6 → ZP) (V : ℕ) : ℤ :=
  ebInt k.ball
    (isqU (CachedJoint.lNX d y))
    (isqU (CachedJoint.lGX d y))
    (CachedJoint.lY1 y)
    (CachedJoint.lYinf y)
    (isqU (CachedJoint.lSX t d y))
    (CachedJoint.lSY1 t d y)
    (CachedJoint.lSYinf t d y) +
  k.ball 9 * V + k.ball 10 * (CachedJoint.lY1 y : ℤ)

def yL1 : ℕ := zabs (jy h 12) + zabs (jy h 13)

def yX : ℕ :=
  zabs (jy h 12) * zabs (jy h 12) +
  zabs (jy h 13) * zabs (jy h 13)

def Q2 (tb : Tab) (A B : Lab) : ℤ :=
  (pQ tb A B).1 ^ 2 + (pQ tb A B).2 ^ 2

def jOInt (tb : Tab) (c : Cfg) (t : T2Cfg) (A B : Lab) (a b : LabelData) (h : ℕ) (ka kb : LabelCoeffs) (kp : PairCoeffs) (kc : CommonCoeffs) : ℤ :=
  labelInt t ka a (jy0 h)
    (isqU (CachedJoint.jVXA a h (CachedJoint.jDO tb c A B h)).toNat) +
  labelInt t kb b (jy1 h)
    (isqU (CachedJoint.jVXB b h (CachedJoint.jDO tb c A B h)).toNat) +
  kc.UX * (isqU (CachedJoint.jUX a b h).toNat) +
  kc.Y1 * ((CachedJoint.lY1 (jy0 h) : ℤ) + (CachedJoint.lY1 (jy1 h) : ℤ)) +
  kp.Oy * yL1 h + kp.Ox * (isqU (yX h) : ℤ)

def jUInt (tb : Tab) (_c : Cfg) (t : T2Cfg) (A B : Lab) (a b : LabelData) (h : ℕ) (ka kb : LabelCoeffs) (kp : PairCoeffs) (kc : CommonCoeffs) : ℤ :=
  labelInt t ka a (jy0 h)
    (isqU (CachedJoint.jVXA a h (CachedJoint.jDU tb A B h)).toNat) +
  labelInt t kb b (jy1 h)
    (isqU (CachedJoint.jVXB b h (CachedJoint.jDU tb A B h)).toNat) +
  kc.UX * (isqU (CachedJoint.jUX a b h).toNat) +
  kc.Y1 * ((CachedJoint.lY1 (jy0 h) : ℤ) + (CachedJoint.lY1 (jy1 h) : ℤ)) +
  (kp.Uy + kp.UQNy * (isqU (Q2 tb A B).toNat : ℤ)) *
    (zabs (jy h 12) : ℤ)

def jOOriginal (tb : Tab) (c : Cfg) (A B : Lab)
    (a b : LabelData) (h : ℕ) : ℤ :=
  CachedJoint.lC c a (jy0 h) + CachedJoint.lC c b (jy1 h) +
  12 * c.Z * (zv (jy h 12) * (pQ tb A B).1 + zv (jy h 13) * (pQ tb A B).2)

def jUOriginal (tb : Tab) (c : Cfg) (A B : Lab)
    (a b : LabelData) (h : ℕ) : ℤ :=
  CachedJoint.lC c a (jy0 h) + CachedJoint.lC c b (jy1 h) +
  zv (jy h 12) * (Q2 tb A B - 6 * c.Z ^ 2)

def jORhs (tb : Tab) (c : Cfg) (A B : Lab) (a b : LabelData)
    (h : ℕ) (D : ℤ) : ℤ :=
  D * |jOOriginal tb c A B a b h|

def jURhs (tb : Tab) (c : Cfg) (A B : Lab) (a b : LabelData)
    (h : ℕ) (D : ℤ) : ℤ :=
  D * |jUOriginal tb c A B a b h|

/-- **Integer joint O test.**  The final comparison is the exact integer
comparison `D*(jRhs + correction) < D*|original integer|`. -/
def jointOBInt (D : ℤ) (tb : Tab) (c : Cfg) (t : T2Cfg) (A B : Lab) (a b : LabelData) (h : ℕ) (ka kb : LabelCoeffs) (kp : PairCoeffs)
    (kc : CommonCoeffs) : Bool :=
  let Dn := CachedJoint.jDO tb c A B h
  CachedJoint.jCommon t a b h &&
  decide (CachedJoint.jVXA a h Dn ≤ (isqU (CachedJoint.jVXA a h Dn).toNat : ℤ) ^ 2) &&
  decide (CachedJoint.jVXB b h Dn ≤ (isqU (CachedJoint.jVXB b h Dn).toNat : ℤ) ^ 2) &&
  Nat.ble (yX h) (Nat.mul (isqU (yX h)) (isqU (yX h))) &&
  decide (jOInt tb c t A B a b h ka kb kp kc <
    jORhs tb c A B a b h D)

/-- **Integer joint U test.**  It uses exactly the original common and
square-root guards, including the `Q2` guard. -/
def jointUBInt (D : ℤ) (tb : Tab) (c : Cfg) (t : T2Cfg) (A B : Lab) (a b : LabelData) (h : ℕ) (ka kb : LabelCoeffs) (kp : PairCoeffs)
    (kc : CommonCoeffs) : Bool :=
  let Dn := CachedJoint.jDU tb A B h
  CachedJoint.jCommon t a b h &&
  decide (CachedJoint.jVXA a h Dn ≤ (isqU (CachedJoint.jVXA a h Dn).toNat : ℤ) ^ 2) &&
  decide (CachedJoint.jVXB b h Dn ≤ (isqU (CachedJoint.jVXB b h Dn).toNat : ℤ) ^ 2) &&
  decide (Q2 tb A B ≤ ((isqU (Q2 tb A B).toNat : ℤ) ^ 2)) &&
  decide (jUInt tb c t A B a b h ka kb kp kc <
    jURhs tb c A B a b h D)

end decision

/-!
### Exact transport to the cached decisions

This candidate deliberately uses only coefficient equalities and the prior
`ebInt_eq`; it makes no comparison or output assumption.  The final strict comparison cancels the positive denominator for both edge types.
-/

private theorem positive_mul_lt (D : ℤ) (x y : ℚ) (hD : 0 < (D : ℚ)) :
    (D : ℚ) * x < (D : ℚ) * y ↔ x < y := by
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left h hD.le
  · intro h
    exact mul_lt_mul_of_pos_left h hD

private theorem labelInt_eq (D : ℤ) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ)
    (L : Lab) (d : LabelData) (y : I6 → ZP) (V : ℕ) (k : LabelCoeffs)
    (hv : LabelValid D pq tq (c.Z : ℚ) ((6+pq.E)*pq.eps1+pq.E) (labS L) k)
    (hd : 0 ≤ (D : ℚ)) (hz : 0 ≤ (c.Z : ℚ)) (hs : 0 ≤ labS L) :
    (labelInt t k d y V : ℚ) = (D:ℚ)*(CachedJoint.lEB c pq t tq L d y +
      4*pq.pihi*labS L*V + 4*pq.s6hi*pq.pihi*labS L*(c.Z:ℚ)^2*
      ((6+pq.E)*pq.eps1+pq.E)*(CachedJoint.lY1 y : ℚ)) := by
  have eb := ebInt_eq D pq tq (c.Z:ℚ) ((6+pq.E)*pq.eps1+pq.E) (labS L) k.ball hv hd hz hs
    (isqU (CachedJoint.lNX d y)) (isqU (CachedJoint.lGX d y)) (CachedJoint.lY1 y)
    (CachedJoint.lYinf y) (isqU (CachedJoint.lSX t d y)) (CachedJoint.lSY1 t d y) (CachedJoint.lSYinf t d y)
  change (ebInt _ _ _ _ _ _ _ _ : ℚ) = (D:ℚ)*CachedJoint.lEB c pq t tq L d y at eb
  have k9 := hv (9 : Fin 11)
  have k10 := hv (10 : Fin 11)
  change (k.ball 9 : ℚ) = (D:ℚ)*(4*pq.pihi*labS L) at k9
  change (k.ball 10 : ℚ) = (D:ℚ)*(4*pq.s6hi*pq.pihi*labS L*(c.Z:ℚ)^2*((6+pq.E)*pq.eps1+pq.E)) at k10
  simp only [labelInt,Int.cast_add,Int.cast_mul,Int.cast_natCast,eb,k9,k10]
  ring

private theorem scaled_lt (D x k : ℤ) (R C : ℚ) (hd : 0 < (D : ℚ))
    (hx : (x : ℚ) = (D : ℚ)*(R+C)) :
    (x < D*|k|) = (R < |(k:ℚ)|-C) := by
  apply propext
  calc
    x < D*|k| ↔ (x:ℚ) < ((D*|k|:ℤ):ℚ) := Rat.intCast_lt_intCast.symm
    _ ↔ R+C < |(k:ℚ)| := by rw [hx,Int.cast_mul,Int.cast_abs,positive_mul_lt D _ _ hd]
    _ ↔ R < |(k:ℚ)|-C := lt_sub_iff_add_lt.symm

theorem jointOBInt_eq (D : ℤ) (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg)
    (tq : TParQ) (A B : Lab) (a b : LabelData) (h : ℕ)
    (ka kb : LabelCoeffs) (kp : PairCoeffs) (kc : CommonCoeffs)
    (ha : LabelValid D pq tq (c.Z : ℚ) ((6 + pq.E) * pq.eps1 + pq.E)
      (labS A) ka)
    (hb : LabelValid D pq tq (c.Z : ℚ) ((6 + pq.E) * pq.eps1 + pq.E)
      (labS B) kb)
    (hp : PairValid D pq tb (c.Z : ℚ) (labS A + labS B) kp)
    (hc : CommonValid D pq tq (c.Z : ℚ) ((6 + pq.E) * pq.eps1 + pq.E) kc)
    (hD : 0 < (D : ℚ)) (hZ : 0 ≤ (c.Z : ℚ))
    (hsA : 0 ≤ labS A) (hsB : 0 ≤ labS B) :
    jointOBInt D tb c t A B a b h ka kb kp kc =
      CachedJoint.jointOB tb c pq t tq A B a b h := by
  let vnA := isqU (CachedJoint.jVXA a h (CachedJoint.jDO tb c A B h)).toNat
  let vnB := isqU (CachedJoint.jVXB b h (CachedJoint.jDO tb c A B h)).toNat
  let R := CachedJoint.jRhs c pq t tq A B a b h vnA vnB
    ((yL1 h:ℚ)*tb.epsU) (24*pq.pihi^2*(c.Z:ℚ)^2*(labS A+labS B)^2*(isqU (yX h):ℚ))
  let C : ℚ := ((CachedJoint.lY1 (jy0 h):ℚ) + CachedJoint.lY1 (jy1 h))*
    (pq.E*(12+pq.E))*(c.Z:ℚ)^2 + 72*(c.Z:ℚ)^2*tb.epsU*(yL1 h:ℚ)
  have la := labelInt_eq D c pq t tq A a (jy0 h) vnA ka ha hD.le hZ hsA
  have lb := labelInt_eq D c pq t tq B b (jy1 h) vnB kb hb hD.le hZ hsB
  dsimp only [vnA,vnB] at la lb
  have hL : (jOInt tb c t A B a b h ka kb kp kc : ℚ) = (D:ℚ)*(R+C) := by
    unfold jOInt R C CachedJoint.jRhs
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,la,lb,hp.1,hp.2.1,hc.1,hc.2]
    dsimp only [vnA,vnB]
    ring
  have cmp := scaled_lt D (jOInt tb c t A B a b h ka kb kp kc) (jOOriginal tb c A B a b h) R C hD hL
  unfold jointOBInt CachedJoint.jointOB
  apply congrArg₂ Bool.and rfl
  change decide (jOInt tb c t A B a b h ka kb kp kc < D*|jOOriginal tb c A B a b h|) = _
  rw [decide_eq_decide,cmp]
  simp [R,C,vnA,vnB,jOOriginal,yL1,yX]

theorem jointUBInt_eq (D : ℤ) (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg)
    (tq : TParQ) (A B : Lab) (a b : LabelData) (h : ℕ)
    (ka kb : LabelCoeffs) (kp : PairCoeffs) (kc : CommonCoeffs)
    (ha : LabelValid D pq tq (c.Z : ℚ) ((6 + pq.E) * pq.eps1 + pq.E)
      (labS A) ka)
    (hb : LabelValid D pq tq (c.Z : ℚ) ((6 + pq.E) * pq.eps1 + pq.E)
      (labS B) kb)
    (hp : PairValid D pq tb (c.Z : ℚ) (labS A + labS B) kp)
    (hc : CommonValid D pq tq (c.Z : ℚ) ((6 + pq.E) * pq.eps1 + pq.E) kc)
    (hD : 0 < (D : ℚ)) (hZ : 0 < (c.Z : ℚ))
    (hsA : 0 ≤ labS A) (hsB : 0 ≤ labS B) :
    jointUBInt D tb c t A B a b h ka kb kp kc =
      CachedJoint.jointUB tb c pq t tq A B a b h := by
  let vnA := isqU (CachedJoint.jVXA a h (CachedJoint.jDU tb A B h)).toNat
  let vnB := isqU (CachedJoint.jVXB b h (CachedJoint.jDU tb A B h)).toNat
  let R := CachedJoint.jRhs c pq t tq A B a b h vnA vnB
    ((zabs (jy h 12):ℚ)*((12+6*tb.epsU)*tb.epsU)/6) (24*pq.pihi^2*(c.Z:ℚ)^2*(labS A+labS B)^2*(1+((isqU (Q2 tb A B).toNat:ℚ)/(c.Z:ℚ)+6*tb.epsU)/6)*(zabs (jy h 12):ℚ))
  let C : ℚ := ((CachedJoint.lY1 (jy0 h):ℚ) + CachedJoint.lY1 (jy1 h))*
    (pq.E*(12+pq.E))*(c.Z:ℚ)^2 + (zabs (jy h 12):ℚ)*(c.Z:ℚ)^2*(6*tb.epsU*(12+6*tb.epsU))
  have la := labelInt_eq D c pq t tq A a (jy0 h) vnA ka ha hD.le hZ.le hsA
  have lb := labelInt_eq D c pq t tq B b (jy1 h) vnB kb hb hD.le hZ.le hsB
  dsimp only [vnA,vnB] at la lb
  have hL : (jUInt tb c t A B a b h ka kb kp kc : ℚ) = (D:ℚ)*(R+C) := by
    unfold jUInt R C CachedJoint.jRhs
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,la,lb,hp.2.2.1,hp.2.2.2,hc.1,hc.2]
    dsimp only [vnA,vnB]
    have core (s e q y : ℚ) : 24*pq.pihi^2*(c.Z:ℚ)^2*s^2*(1+(q/(c.Z:ℚ)+6*e)/6)*y =
        24*pq.pihi^2*(c.Z:ℚ)^2*s^2*(1+e)*y + 4*pq.pihi^2*(c.Z:ℚ)*s^2*q*y := by
      field_simp [hZ.ne']
      ring
    rw [core]
    ring
  have cmp := scaled_lt D (jUInt tb c t A B a b h ka kb kp kc) (jUOriginal tb c A B a b h) R C hD hL
  unfold jointUBInt CachedJoint.jointUB
  apply congrArg₂ Bool.and rfl
  change decide (jUInt tb c t A B a b h ka kb kp kc < D*|jUOriginal tb c A B a b h|) = _
  rw [decide_eq_decide,cmp]
  simp [R,C,vnA,vnB,jUOriginal,Q2]

/-!
### Finite coefficient table and hint semantics

A concrete exporter table supplies the denominator, finite radius lists, and
coefficient functions.  `JointTableValid` is the only admission ticket: every
listed radius and radius sum must satisfy the exact rational equalities above.
No fallback row is accepted by the interface.
-/

structure JointTable where
  D : ℤ
  radii : List Nat
  radiusSums : List Nat
  label : Nat → LabelCoeffs
  pair : Nat → PairCoeffs
  common : CommonCoeffs

def JointTableValid (tb : Tab) (c : Cfg) (pq : ParQ) (tq : TParQ)
    (T : JointTable) : Prop :=
  0 < T.D ∧
  CommonValid T.D pq tq (c.Z : ℚ) ((6 + pq.E) * pq.eps1 + pq.E) T.common ∧
  (∀ s ∈ T.radii, LabelValid T.D pq tq (c.Z : ℚ)
    ((6 + pq.E) * pq.eps1 + pq.E) ((s : ℚ) / 2 ^ 30) (T.label s)) ∧
  (∀ s ∈ T.radiusSums, PairValid T.D pq tb (c.Z : ℚ)
    ((s : ℚ) / 2 ^ 30) (T.pair s))

theorem jointOBInt_table_eq (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg)
    (tq : TParQ) (A B : Lab) (a b : LabelData) (h : ℕ) (T : JointTable)
    (hv : JointTableValid tb c pq tq T)
    (hA : A.sn ∈ T.radii) (hB : B.sn ∈ T.radii)
    (hSum : A.sn + B.sn ∈ T.radiusSums)
    (hZ : 0 ≤ (c.Z : ℚ))
    (hsA : 0 ≤ labS A) (hsB : 0 ≤ labS B)
    (hSA : labS A = ((A.sn : ℚ) / 2 ^ 30))
    (hSB : labS B = ((B.sn : ℚ) / 2 ^ 30))
    (hSS : labS A + labS B = (((A.sn + B.sn : ℕ) : ℚ) / 2 ^ 30)) :
    jointOBInt T.D tb c t A B a b h (T.label A.sn) (T.label B.sn)
      (T.pair (A.sn + B.sn)) T.common =
      CachedJoint.jointOB tb c pq t tq A B a b h := by
  have hva : LabelValid T.D pq tq (c.Z : ℚ)
      ((6 + pq.E) * pq.eps1 + pq.E) (labS A) (T.label A.sn) := by
    rw [hSA]
    exact hv.2.2.1 A.sn hA
  have hvb : LabelValid T.D pq tq (c.Z : ℚ)
      ((6 + pq.E) * pq.eps1 + pq.E) (labS B) (T.label B.sn) := by
    rw [hSB]
    exact hv.2.2.1 B.sn hB
  have hvp : PairValid T.D pq tb (c.Z : ℚ)
      (labS A + labS B) (T.pair (A.sn + B.sn)) := by
    rw [hSS]
    exact hv.2.2.2 (A.sn + B.sn) hSum
  have hD : 0 < (T.D : ℚ) := Int.cast_pos.mpr hv.1
  exact jointOBInt_eq T.D tb c pq t tq A B a b h
    (T.label A.sn) (T.label B.sn) (T.pair (A.sn + B.sn)) T.common
    hva hvb hvp hv.2.1
    hD hZ hsA hsB

theorem jointUBInt_table_eq (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg)
    (tq : TParQ) (A B : Lab) (a b : LabelData) (h : ℕ) (T : JointTable)
    (hv : JointTableValid tb c pq tq T)
    (hA : A.sn ∈ T.radii) (hB : B.sn ∈ T.radii)
    (hSum : A.sn + B.sn ∈ T.radiusSums)
    (hZ : 0 < (c.Z : ℚ))
    (hsA : 0 ≤ labS A) (hsB : 0 ≤ labS B)
    (hSA : labS A = ((A.sn : ℚ) / 2 ^ 30))
    (hSB : labS B = ((B.sn : ℚ) / 2 ^ 30))
    (hSS : labS A + labS B = (((A.sn + B.sn : ℕ) : ℚ) / 2 ^ 30)) :
    jointUBInt T.D tb c t A B a b h (T.label A.sn) (T.label B.sn)
      (T.pair (A.sn + B.sn)) T.common =
      CachedJoint.jointUB tb c pq t tq A B a b h := by
  have hva : LabelValid T.D pq tq (c.Z : ℚ)
      ((6 + pq.E) * pq.eps1 + pq.E) (labS A) (T.label A.sn) := by
    rw [hSA]
    exact hv.2.2.1 A.sn hA
  have hvb : LabelValid T.D pq tq (c.Z : ℚ)
      ((6 + pq.E) * pq.eps1 + pq.E) (labS B) (T.label B.sn) := by
    rw [hSB]
    exact hv.2.2.1 B.sn hB
  have hvp : PairValid T.D pq tb (c.Z : ℚ)
      (labS A + labS B) (T.pair (A.sn + B.sn)) := by
    rw [hSS]
    exact hv.2.2.2 (A.sn + B.sn) hSum
  have hD : 0 < (T.D : ℚ) := Int.cast_pos.mpr hv.1
  exact jointUBInt_eq T.D tb c pq t tq A B a b h
    (T.label A.sn) (T.label B.sn) (T.pair (A.sn + B.sn)) T.common
    hva hvb hvp hv.2.1
    hD hZ hsA hsB

/-- The hint positions `o` and `u` have the same meaning as in the cached
decision: each is used only as the seed `h` of the corresponding joint test. -/
def rowDecisionInt (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (_tq : TParQ)
    (labs : List Lab) (data : Nat → Packed) (keepO keepU i j o u : ℕ)
    (T : JointTable) : Bool :=
  let A := labs.getD i labD
  let B := labs.getD j labD
  let a := unpack (data i)
  let b := unpack (data j)
  (keepO.testBit j || edgeOB tb pq A B ||
    jointOBInt T.D tb c t A B a b o
      (T.label A.sn) (T.label B.sn) (T.pair (A.sn + B.sn)) T.common) &&
  (keepU.testBit j || edgeUB tb pq A B ||
    jointUBInt T.D tb c t A B a b u
      (T.label A.sn) (T.label B.sn) (T.pair (A.sn + B.sn)) T.common)

theorem rowDecisionInt_eq (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg)
    (tq : TParQ) (labs : List Lab) (data : Nat → Packed)
    (keepO keepU i j o u : ℕ) (T : JointTable)
    (hv : JointTableValid tb c pq tq T)
    (hA : (labs.getD i labD).sn ∈ T.radii)
    (hB : (labs.getD j labD).sn ∈ T.radii)
    (hSum : (labs.getD i labD).sn + (labs.getD j labD).sn ∈ T.radiusSums)
    (hZ : 0 < (c.Z : ℚ))
    (hsA : 0 ≤ labS (labs.getD i labD))
    (hsB : 0 ≤ labS (labs.getD j labD))
    (hSA : labS (labs.getD i labD) =
      (((labs.getD i labD).sn : ℚ) / 2 ^ 30))
    (hSB : labS (labs.getD j labD) =
      (((labs.getD j labD).sn : ℚ) / 2 ^ 30))
    (hSS : labS (labs.getD i labD) + labS (labs.getD j labD) =
      ((((labs.getD i labD).sn + (labs.getD j labD).sn : ℕ) : ℚ) / 2 ^ 30)) :
    rowDecisionInt tb c pq t tq labs data keepO keepU i j o u T =
      CachedJoint.rowDecision tb c pq t tq labs data keepO keepU i j o u := by
  have hO := jointOBInt_table_eq tb c pq t tq (labs.getD i labD)
      (labs.getD j labD) (unpack (data i)) (unpack (data j)) o T hv
      hA hB hSum hZ.le hsA hsB hSA hSB hSS
  have hU := jointUBInt_table_eq tb c pq t tq (labs.getD i labD)
      (labs.getD j labD) (unpack (data i)) (unpack (data j)) u T hv
      hA hB hSum hZ hsA hsB hSA hSB hSS
  simp only [rowDecisionInt, CachedJoint.rowDecision, hO, hU]

end

#print axioms rowDecisionInt_eq
run_cmd do
  for decl in [``jointOBInt_eq, ``jointUBInt_eq, ``rowDecisionInt_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.ScaledJoint
