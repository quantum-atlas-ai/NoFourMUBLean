import KernelAtlas.Joint2K

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open Hadamard6 NoFourMUBs NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Each retained bit is looked up in both directions. Each excluded pair uses one physical ordering. -/
noncomputable def decision (tb : Tab) (c : Cfg) (pq : ParQ) (t : T2Cfg) (tq : TParQ)
    (labs : List Lab) (oR uR : Nat → Nat) (i j o u : Nat) : Bool :=
  let a := labs.getD i labD
  let b := labs.getD j labD
  (((oR i).testBit j && (oR j).testBit i) || edgeOB tb pq a b || jointOB tb c pq t tq a b o) &&
  (((uR i).testBit j && (uR j).testBit i) || edgeUB tb pq a b || jointUB tb c pq t tq a b u)
end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
