set_option autoImplicit false
local notation "ℕ" => Nat
local notation "I6" => Sum (Fin 3) (Fin 3)
namespace NoFourMUBs.KernelAtlas
noncomputable section

structure V12 where
  a0 : ℕ
  b0 : ℕ
  a1 : ℕ
  b1 : ℕ
  a2 : ℕ
  b2 : ℕ
  a3 : ℕ
  b3 : ℕ
  a4 : ℕ
  b4 : ℕ
  a5 : ℕ
  b5 : ℕ

def V12.zero : V12 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def V12.add (x y : V12) : V12 :=
  ⟨x.a0 + y.a0, x.b0 + y.b0, x.a1 + y.a1, x.b1 + y.b1, x.a2 + y.a2, x.b2 + y.b2, x.a3 + y.a3, x.b3 + y.b3,
    x.a4 + y.a4, x.b4 + y.b4, x.a5 + y.a5, x.b5 + y.b5⟩

def V12.re (x : V12) : I6 → ℕ
  | .inl 0 => x.a0 | .inl 1 => x.a1 | .inl 2 => x.a2 | .inr 0 => x.a3 | .inr 1 => x.a4 | .inr 2 => x.a5

def V12.im (x : V12) : I6 → ℕ
  | .inl 0 => x.b0 | .inl 1 => x.b1 | .inl 2 => x.b2 | .inr 0 => x.b3 | .inr 1 => x.b4 | .inr 2 => x.b5

inductive CT where
  | leaf : CT
  | node (k : ℕ) (v : V12) (l r : CT) : CT

def CT.k (t : CT) : ℕ := CT.rec (motive := fun _ => ℕ) 0 (fun k _ _ _ _ _ => k) t

def CT.v (t : CT) : V12 := CT.rec (motive := fun _ => V12) V12.zero (fun _ v _ _ _ _ => v) t

def CT.l (t : CT) : CT := CT.rec (motive := fun _ => CT) CT.leaf (fun _ _ l _ _ _ => l) t

def CT.r (t : CT) : CT := CT.rec (motive := fun _ => CT) CT.leaf (fun _ _ _ r _ _ => r) t

structure Thr where
  thi : ℕ
  tlo : ℕ
  thr : ℕ

structure Cfg where
  /-- the offset of one node value (`2^{p+1}`); a bin sum carries `6·boff`. -/
  boff : ℕ
  /-- `Z = 2^p`. -/
  Z : ℕ
  /-- `6 Z²`. -/
  six : ℕ
  /-- `⌈√6 Z⌉` (upper bound). -/
  s6z : ℕ
  /-- `2^q`. -/
  q2 : ℕ
  /-- `⌈E 2^q⌉`. -/
  eq : ℕ
  /-- the row `j = 0` (`e(u₀) = 1`), offset `boff`. -/
  W0 : V12
  lv : ℕ → Thr

def sqd (C a : ℕ) : ℕ := cond (Nat.ble C a) (a - C) (C - a)

def nsq (C a b : ℕ) : ℕ := sqd C a * sqd C a + sqd C b * sqd C b

def colRej (t : Thr) (N : ℕ) : Bool := Nat.blt t.thi N || Nat.blt N t.tlo

def newt (N x : ℕ) : ℕ := (x + N / x) / 2 + 2

def dterm (c : Cfg) (N : ℕ) : ℕ :=
  (c.q2 * sqd c.six N) / (c.Z * (newt N (newt N c.s6z) + c.s6z)) - c.eq

def frobB (c : Cfg) (t : Thr) (N0 N1 N2 N3 N4 N5 : ℕ) : Bool :=
  Nat.blt t.thr (dterm c N0 * dterm c N0 + dterm c N1 * dterm c N1 + dterm c N2 * dterm c N2 +
    dterm c N3 * dterm c N3 + dterm c N4 * dterm c N4 + dterm c N5 * dterm c N5)

def rejN (c : Cfg) (t : Thr) (N0 N1 N2 N3 N4 N5 : ℕ) : Bool :=
  colRej t N0 || (colRej t N1 || (colRej t N2 || (colRej t N3 || (colRej t N4 || (colRej t N5 ||
    frobB c t N0 N1 N2 N3 N4 N5)))))

def rejectB (c : Cfg) (t : Thr) (acc : V12) : Bool :=
  rejN c t (nsq (6 * c.boff) acc.a0 acc.b0) (nsq (6 * c.boff) acc.a1 acc.b1) (nsq (6 * c.boff) acc.a2 acc.b2)
    (nsq (6 * c.boff) acc.a3 acc.b3) (nsq (6 * c.boff) acc.a4 acc.b4) (nsq (6 * c.boff) acc.a5 acc.b5)

abbrev LeafFn := V12 → CT → CT → CT → CT → CT → Bool

def idx : I6 → ℕ
  | .inl i => i.val
  | .inr i => i.val + 3

def mx (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

def mn (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

structure TThr where
  kV : ℕ
  kU : ℕ
  kQ : ℕ
  kA : ℕ
  kB : ℕ
  k1 : ℕ

structure TCfg where
  /-- lane radix `R = 2^L` -/
  R : ℕ
  /-- offset of the frame entries: `T' = T̂ + OT ≥ 0` -/
  OT : ℕ
  /-- `T'_{kji}` at position `36k + 6·idx j + idx i` -/
  TpL : List ℕ
  /-- the lane offsets and their packed forms `ox·Σ_{m<10} R^m`, `og·Σ_{m<10} R^m` -/
  ox : ℕ
  og : ℕ
  OX : ℕ
  OG : ℕ
  /-- `c1 = (6·OT − 1)·ox`, `c0 = (6·OT − 1)(og − 6·ox·six)` -/
  c1 : ℕ
  c0 : ℕ
  /-- `ke ≥ e_N Z²` -/
  ke : ℕ
  /-- scale `2^g` of the final comparison -/
  g : ℕ
  lv : ℕ → TThr

def TCfg.Tp (tc : TCfg) (k : ℕ) (j i : I6) : ℕ := tc.TpL.getD (36 * k + 6 * idx j + idx i) 0

def rowv (W0 : V12) (t1 t2 t3 t4 t5 : CT) : I6 → V12
  | .inl 0 => W0 | .inl 1 => t1.v | .inl 2 => t2.v | .inr 0 => t3.v | .inr 1 => t4.v | .inr 2 => t5.v

structure Lab where
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ
  w4 : ℕ
  w5 : ℕ
  sn : ℕ

def wrapE (k w : ℕ) : ℕ := (k + 288 - w) % 192

def labA (L : Lab) : ℕ := L.sn * 192000000000

def labB : ℕ := 2198484327 * 2 ^ 30

def labQ : ℕ := (2 ^ 30 * 1000000000) ^ 2

def labS1 (e1 e2 e3 e4 e5 : ℕ) : ℕ := 96 + e1 + e2 + e3 + e4 + e5

def labS2 (e1 e2 e3 e4 e5 : ℕ) : ℕ := 96 * 96 + e1 * e1 + e2 * e2 + e3 * e3 + e4 * e4 + e5 * e5

def labTest (A e1 e2 e3 e4 e5 : ℕ) : Bool :=
  Nat.ble labB A &&
    Nat.ble (6 * labS2 e1 e2 e3 e4 e5 * labQ) (6 * ((A - labB) * (A - labB)) + labS1 e1 e2 e3 e4 e5 ^ 2 * labQ)

def labOK (L : Lab) (k1 k2 k3 k4 k5 : ℕ) : Bool :=
  labTest (labA L) (wrapE k1 L.w1) (wrapE k2 L.w2) (wrapE k3 L.w3) (wrapE k4 L.w4) (wrapE k5 L.w5)

noncomputable def leafL (labs : List Lab) : LeafFn := fun _ t1 t2 t3 t4 t5 => labs.any fun L => labOK L t1.k t2.k t3.k t4.k t5.k

abbrev ZP := ℕ × ℕ

def zadd (a b : ZP) : ZP := (Nat.add a.1 b.1, Nat.add a.2 b.2)

def zsub (a b : ZP) : ZP := (Nat.add a.1 b.2, Nat.add a.2 b.1)

def zmul (a b : ZP) : ZP :=
  (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2), Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))

def zabs (a : ZP) : ℕ := sqd a.2 a.1

def znorm (a : ZP) : ZP := cond (Nat.ble a.2 a.1) (Nat.sub a.1 a.2, 0) (0, Nat.sub a.2 a.1)

def zsc (n : ℕ) (a : ZP) : ZP := (Nat.mul n a.1, Nat.mul n a.2)

def sum6N (f : I6 → ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (f (.inl 0)) (f (.inl 1))) (f (.inl 2))) (f (.inr 0))) (f (.inr 1)))
    (f (.inr 2))

def sum6Z (f : I6 → ZP) : ZP :=
  zadd (zadd (zadd (zadd (zadd (f (.inl 0)) (f (.inl 1))) (f (.inl 2))) (f (.inr 0))) (f (.inr 1))) (f (.inr 2))

def max6N (f : I6 → ℕ) : ℕ :=
  mx (mx (mx (mx (mx (f (.inl 0)) (f (.inl 1))) (f (.inl 2))) (f (.inr 0))) (f (.inr 1))) (f (.inr 2))

def all6 (f : I6 → Bool) : Bool :=
  f (.inl 0) && f (.inl 1) && f (.inl 2) && f (.inr 0) && f (.inr 1) && f (.inr 2)

def sum5N (f : I6 → ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (f (.inl 1)) (f (.inl 2))) (f (.inr 0))) (f (.inr 1))) (f (.inr 2))

def sum4N (f : ℕ → ℕ) : ℕ := Nat.add (Nat.add (Nat.add (f 0) (f 1)) (f 2)) (f 3)

def blenF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, lo, _, _ => lo
  | f + 1, lo, hi, X =>
    cond (Nat.blt lo hi)
      (cond (Nat.beq (Nat.shiftRight X (Nat.div (Nat.add lo hi) 2)) 0)
        (blenF f lo (Nat.div (Nat.add lo hi) 2) X) (blenF f (Nat.add (Nat.div (Nat.add lo hi) 2) 1) hi X))
      lo

def newtF : ℕ → ℕ → ℕ → ℕ
  | 0, s, _ => s
  | f + 1, s, X => newtF f (Nat.div (Nat.add s (Nat.div X s)) 2) X

def isqU (X : ℕ) : ℕ :=
  cond (Nat.beq X 0) 0
    (let s := newtF 10 (Nat.shiftLeft 1 (Nat.div (Nat.add (blenF 11 0 1024 X) 1) 2)) X
     cond (Nat.ble X (Nat.mul s s)) s (Nat.add s 1))

structure T2Lv where
  kV : ℕ
  kU : ℕ
  kN : ℕ
  kA : ℕ
  kB : ℕ
  kG : ℕ
  kP : ℕ
  kC1 : ℕ
  kC2 : ℕ
  kD1 : ℕ
  kD2 : ℕ
  k1 : ℕ

structure T2Sc where
  sV : ℕ
  sR : ℕ
  sA1 : ℕ
  sB1 : ℕ
  sA2 : ℕ
  sB2 : ℕ
  s1 : ℕ

structure T2Cfg where
  tc : TCfg
  ke : ℕ
  eZ : ℕ
  g : ℕ
  lv : ℕ → T2Lv
  sc : ℕ → T2Sc

abbrev Rows := I6 → V12

def sZ (c : Cfg) (acc : V12) (i : I6) : ZP × ZP :=
  ((acc.re i, Nat.mul 6 c.boff), (acc.im i, Nat.mul 6 c.boff))

def wZ (c : Cfg) (row : Rows) (j i : I6) : ZP × ZP := (((row j).re i, c.boff), ((row j).im i, c.boff))

def JtZ (c : Cfg) (acc : V12) (row : Rows) (i j : I6) : ZP :=
  znorm (zsub (zmul (sZ c acc i).1 (wZ c row j i).2) (zmul (sZ c acc i).2 (wZ c row j i).1))

def RtZ (c : Cfg) (acc : V12) (row : Rows) (i j : I6) : ZP :=
  znorm (zadd (zmul (sZ c acc i).1 (wZ c row j i).1) (zmul (sZ c acc i).2 (wZ c row j i).2))

def BtZ (c : Cfg) (t : T2Cfg) (acc : V12) (row : Rows) (i : I6) (k : ℕ) : ZP :=
  znorm (sum6Z fun j => zsc (t.tc.Tp k j i) (JtZ c acc row i j))

def NN (c : Cfg) (acc : V12) (i : I6) : ℕ := nsq (Nat.mul 6 c.boff) (acc.re i) (acc.im i)

def hfield (h : ℕ) (i : I6) : ℕ := Nat.mod (Nat.shiftRight h (Nat.add 2 (Nat.mul 10 (idx i)))) 1024

def yZ (h : ℕ) (i : I6) : ZP := (hfield h i, 512)

def ymag (h : ℕ) (i : I6) : ℕ := zabs (yZ h i)

def SqN (c : Cfg) (acc : V12) (i : I6) : ℕ := isqU (NN c acc i)

def lin2B (c : Cfg) (t : T2Cfg) (d h : ℕ) (acc : V12) (row : Rows) : Bool :=
  let Jt := JtZ c acc row
  let Rt := RtZ c acc row
  let y := yZ h
  let ym := ymag h
  let GJ : I6 → ZP := fun j => sum6Z fun i => zmul (y i) (Jt i j)
  let GR : I6 → ZP := fun j => sum6Z fun i => zmul (y i) (Rt i j)
  let Bk : ℕ → ZP := fun k => sum6Z fun i => zmul (y i) (BtZ c t acc row i k)
  let SJ := sum5N fun j => zabs (GJ j)
  let UX := sum4N fun k => Nat.mul (zabs (Bk k)) (zabs (Bk k))
  let GX := max6N fun j => Nat.add (Nat.mul (zabs (GR j)) (zabs (GR j))) (Nat.mul (zabs (GJ j)) (zabs (GJ j)))
  let NX := sum6N fun i => Nat.mul (Nat.mul (ym i) (ym i)) (sum6N fun j => Nat.mul (zabs (Jt i j)) (zabs (Jt i j)))
  let Sp : I6 → ℕ := fun i => Nat.add (SqN c acc i) t.eZ
  let SX := sum6N fun i => Nat.mul (Nat.mul (ym i) (ym i)) (Nat.mul (Sp i) (Sp i))
  let SY1 := sum6N fun i => Nat.mul (ym i) (Sp i)
  let SYinf := max6N fun i => Nat.mul (ym i) (Sp i)
  let Y1 := sum6N ym
  let Yinf := max6N ym
  let Ct := zabs (sum6Z fun i => zmul (y i) (NN c acc i, c.six))
  let Ub := isqU UX
  let NJ := isqU NX
  let Gb := isqU GX
  let SY2 := isqU SX
  let l := t.lv d
  let rhs := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul l.kV SJ) (Nat.mul l.kU Ub))
    (Nat.mul l.kN NJ)) (mn (Nat.mul l.kA Yinf) (Nat.mul l.kB Y1))) (mn (Nat.mul l.kG Gb) (Nat.mul l.kP SY2)))
    (mn (Nat.mul l.kC1 SY2) (Nat.mul l.kC2 SY1))) (mn (Nat.mul l.kD1 SYinf) (Nat.mul l.kD2 SY1))) (Nat.mul l.k1 Y1)
  all6 (fun i => Nat.ble (NN c acc i) (Nat.mul (SqN c acc i) (SqN c acc i))) &&
    (Nat.ble UX (Nat.mul Ub Ub) && (Nat.ble NX (Nat.mul NJ NJ) && (Nat.ble GX (Nat.mul Gb Gb) &&
    (Nat.ble SX (Nat.mul SY2 SY2) && (Nat.blt (Nat.mul t.ke Y1) Ct &&
    Nat.blt rhs (Nat.shiftLeft (Nat.sub Ct (Nat.mul t.ke Y1)) t.g))))))

def scal2B (c : Cfg) (t : T2Cfg) (d : ℕ) (i : I6) (acc : V12) (row : Rows) : Bool :=
  let Jt := JtZ c acc row i
  let SJ := sum5N fun j => zabs (Jt j)
  let QX := sum6N fun j => Nat.mul (zabs (Jt j)) (zabs (Jt j))
  let NJ := isqU QX
  let Sp := Nat.add (SqN c acc i) t.eZ
  let Ct := sqd c.six (NN c acc i)
  let l := t.sc d
  let rhs := Nat.add (Nat.add (Nat.add (Nat.mul l.sV SJ) (Nat.mul l.sR NJ))
    (mn (Nat.add l.sA1 (Nat.mul l.sB1 Sp)) (Nat.add l.sA2 (Nat.mul l.sB2 Sp)))) l.s1
  Nat.ble (NN c acc i) (Nat.mul (SqN c acc i) (SqN c acc i)) && (Nat.ble QX (Nat.mul NJ NJ) &&
    (Nat.blt t.ke Ct && Nat.blt rhs (Nat.shiftLeft (Nat.sub Ct t.ke) t.g)))

def colOf (n : ℕ) : Option I6 :=
  match n with
  | 0 => some (.inl 0) | 1 => some (.inl 1) | 2 => some (.inl 2) | 3 => some (.inr 0) | 4 => some (.inr 1)
  | 5 => some (.inr 2) | _ => none

def tang2B (c : Cfg) (t : T2Cfg) (d h : ℕ) (acc : V12) (row : Rows) : Bool :=
  match Nat.mod h 4 with
  | 1 => match colOf (Nat.mod (Nat.shiftRight h 2) 8) with
    | some i => scal2B c t d i acc row
    | none => false
  | 2 => lin2B c t d h acc row
  | _ => false

abbrev BinFnH := V12 → CT → CT → CT → CT → CT → List ℕ → Option (List ℕ)

def hd (hs : List ℕ) : ℕ := List.headD hs 0

def tl (hs : List ℕ) : List ℕ := List.tail hs

def h5H (ih : BinFnH) (a4 : V12) (c1 c2 c3 c4 t5 : CT) (hs : List ℕ) : Option (List ℕ) :=
  Option.bind (ih (a4.add t5.l.v) c1 c2 c3 c4 t5.l hs) fun hs' => ih (a4.add t5.r.v) c1 c2 c3 c4 t5.r hs'

def h4H (ih : BinFnH) (a3 : V12) (c1 c2 c3 t4 t5 : CT) (hs : List ℕ) : Option (List ℕ) :=
  Option.bind (h5H ih (a3.add t4.l.v) c1 c2 c3 t4.l t5 hs) fun hs' => h5H ih (a3.add t4.r.v) c1 c2 c3 t4.r t5 hs'

def h3H (ih : BinFnH) (a2 : V12) (c1 c2 t3 t4 t5 : CT) (hs : List ℕ) : Option (List ℕ) :=
  Option.bind (h4H ih (a2.add t3.l.v) c1 c2 t3.l t4 t5 hs) fun hs' => h4H ih (a2.add t3.r.v) c1 c2 t3.r t4 t5 hs'

def h2H (ih : BinFnH) (a1 : V12) (c1 t2 t3 t4 t5 : CT) (hs : List ℕ) : Option (List ℕ) :=
  Option.bind (h3H ih (a1.add t2.l.v) c1 t2.l t3 t4 t5 hs) fun hs' => h3H ih (a1.add t2.r.v) c1 t2.r t3 t4 t5 hs'

def kidsH (W0 : V12) (ih : BinFnH) (t1 t2 t3 t4 t5 : CT) (hs : List ℕ) : Option (List ℕ) :=
  Option.bind (h2H ih (W0.add t1.l.v) t1.l t2 t3 t4 t5 hs) fun hs' => h2H ih (W0.add t1.r.v) t1.r t2 t3 t4 t5 hs'

def stepH (c : Cfg) (t : T2Cfg) (d : ℕ) (ih : BinFnH) (acc : V12) (t1 t2 t3 t4 t5 : CT) (hs : List ℕ) :
    Option (List ℕ) :=
  cond (rejectB c (c.lv (d + 1)) acc) (some hs)
    (cond (tang2B c t (d + 1) (hd hs) acc (rowv c.W0 t1 t2 t3 t4 t5)) (some (tl hs))
      (kidsH c.W0 ih t1 t2 t3 t4 t5 (tl hs)))

def allH {α : Type} (l : List α) (f : α → List ℕ → Option (List ℕ)) : List ℕ → Option (List ℕ) :=
  List.rec (motive := fun _ => List ℕ → Option (List ℕ)) (fun hs => some hs)
    (fun a _ r hs => Option.bind (f a hs) r) l

abbrev LeafFnH := ℕ → LeafFn

def leafLH (labs : List Lab) (lab : ℕ → Lab) (n : ℕ) : LeafFnH := fun h acc t1 t2 t3 t4 t5 =>
  cond (Nat.beq (Nat.mod h 4) 3)
    (Nat.blt (Nat.shiftRight h 2) n && labOK (lab (Nat.shiftRight h 2)) t1.k t2.k t3.k t4.k t5.k)
    (leafL labs acc t1 t2 t3 t4 t5)

def baseL (c : Cfg) (t : T2Cfg) (leafOK : LeafFnH) (acc : V12) (t1 t2 t3 t4 t5 : CT) (hs : List ℕ) :
    Option (List ℕ) :=
  cond (rejectB c (c.lv 0) acc) (some hs)
    (cond (tang2B c t 0 (hd hs) acc (rowv c.W0 t1 t2 t3 t4 t5) || leafOK (hd hs) acc t1 t2 t3 t4 t5) (some (tl hs))
      none)

def binL (c : Cfg) (t : T2Cfg) (leafOK : LeafFnH) (d : ℕ) : BinFnH :=
  Nat.rec (motive := fun _ => BinFnH) (baseL c t leafOK) (fun d ih => stepH c t d ih) d

def top5L (c : Cfg) (t : T2Cfg) (leafOK : LeafFnH) (a4 : V12) (c1 c2 c3 c4 : CT) (L5 : List CT) :
    List ℕ → Option (List ℕ) :=
  allH L5 fun c5 => binL c t leafOK 3 (a4.add c5.v) c1 c2 c3 c4 c5

def top4L (c : Cfg) (t : T2Cfg) (leafOK : LeafFnH) (a3 : V12) (c1 c2 c3 : CT) (L4 L5 : List CT) :
    List ℕ → Option (List ℕ) :=
  allH L4 fun c4 => top5L c t leafOK (a3.add c4.v) c1 c2 c3 c4 L5

def top3L (c : Cfg) (t : T2Cfg) (leafOK : LeafFnH) (a2 : V12) (c1 c2 : CT) (L3 L4 L5 : List CT) :
    List ℕ → Option (List ℕ) :=
  allH L3 fun c3 => top4L c t leafOK (a2.add c3.v) c1 c2 c3 L4 L5

def subL (c : Cfg) (t : T2Cfg) (leafOK : LeafFnH) (c1 c2 : CT) (L3 L4 L5 : List CT) (hs : List ℕ) : Bool :=
  Option.isSome (top3L c t leafOK ((c.W0.add c1.v).add c2.v) c1 c2 L3 L4 L5 hs)

end
end NoFourMUBs.KernelAtlas
