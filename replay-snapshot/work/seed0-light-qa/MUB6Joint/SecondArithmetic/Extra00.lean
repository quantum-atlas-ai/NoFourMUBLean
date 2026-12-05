import MUB6Joint.SecondArithmetic.Tangent
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed1Check.Extra00
open NoFourMUBs.KernelAtlas

/-- Exact integer tangent check of the published seed-1 bin centred at (6, 6, 146, 10, 142). -/
theorem check000 : tang2B cfg t2cfg 1 3575866175340981426 (((((cfg.W0.add T1_0.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_8.r.r.v)
    (rowv cfg.W0 T1_0.l.r T2_0.l.r T3_9.l.l T4_0.r.l T5_8.r.r) = true := by
  decide +kernel

#print axioms check000

/-- Exact integer tangent check of the published seed-1 bin centred at (6, 6, 146, 10, 146). -/
theorem check001 : tang2B cfg t2cfg 1 3319160743417146302 (((((cfg.W0.add T1_0.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v)
    (rowv cfg.W0 T1_0.l.r T2_0.l.r T3_9.l.l T4_0.r.l T5_9.l.l) = true := by
  decide +kernel

#print axioms check001

/-- Exact integer tangent check of the published seed-1 bin centred at (14, 2, 146, 22, 150). -/
theorem check002 : tang2B cfg t2cfg 1 1175043686060429626 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_1.l.r.v).add T5_9.l.r.v)
    (rowv cfg.W0 T1_0.r.r T2_0.l.l T3_9.l.l T4_1.l.r T5_9.l.r) = true := by
  decide +kernel

#print axioms check002

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 1, 93, 9, 89). -/
theorem check003 : tang2B cfg t2cfg 0 3868904109759422462 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.l.v).add T3_5.r.r.l.v).add T4_0.r.l.l.v).add T5_5.r.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.l T3_5.r.r.l T4_0.r.l.l T5_5.r.l.l) = true := by
  decide +kernel

#print axioms check003

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 1, 95, 9, 89). -/
theorem check004 : tang2B cfg t2cfg 0 3833328117905235966 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.l.v).add T3_5.r.r.r.v).add T4_0.r.l.l.v).add T5_5.r.l.l.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.l T3_5.r.r.r T4_0.r.l.l T5_5.r.l.l) = true := by
  decide +kernel

#print axioms check004

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 1, 95, 9, 89). -/
theorem check005 : tang2B cfg t2cfg 0 3837524022099288062 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.l.v).add T3_5.r.r.r.v).add T4_0.r.l.l.v).add T5_5.r.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.l T3_5.r.r.r T4_0.r.l.l T5_5.r.l.l) = true := by
  decide +kernel

#print axioms check005

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 1, 97, 9, 89). -/
theorem check006 : tang2B cfg t2cfg 0 3617366089719164590 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.l.v).add T3_6.l.l.l.v).add T4_0.r.l.l.v).add T5_5.r.l.l.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.l T3_6.l.l.l T4_0.r.l.l T5_5.r.l.l) = true := by
  decide +kernel

#print axioms check006

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 1, 95, 11, 89). -/
theorem check007 : tang2B cfg t2cfg 0 3941238612871684094 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.l.v).add T3_5.r.r.r.v).add T4_0.r.l.r.v).add T5_5.r.l.l.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.l T3_5.r.r.r T4_0.r.l.r T5_5.r.l.l) = true := by
  decide +kernel

#print axioms check007

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 3, 95, 11, 89). -/
theorem check008 : tang2B cfg t2cfg 0 3473163572379443198 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.r.v).add T3_5.r.r.r.v).add T4_0.r.l.r.v).add T5_5.r.l.l.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.r T3_5.r.r.r T4_0.r.l.r T5_5.r.l.l) = true := by
  decide +kernel

#print axioms check008

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 95, 11, 89). -/
theorem check009 : tang2B cfg t2cfg 0 2500997339271929398 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_5.r.r.r.v).add T4_0.r.l.r.v).add T5_5.r.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_5.r.r.r T4_0.r.l.r T5_5.r.l.l) = true := by
  decide +kernel

#print axioms check009

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 1, 97, 11, 89). -/
theorem check010 : tang2B cfg t2cfg 0 3914313720481955838 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.l.v).add T3_6.l.l.l.v).add T4_0.r.l.r.v).add T5_5.r.l.l.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.l T3_6.l.l.l T4_0.r.l.r T5_5.r.l.l) = true := by
  decide +kernel

#print axioms check010

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 3, 95, 13, 89). -/
theorem check011 : tang2B cfg t2cfg 0 3374409758504243198 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.r.v).add T3_5.r.r.r.v).add T4_0.r.r.l.v).add T5_5.r.l.l.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.r T3_5.r.r.r T4_0.r.r.l T5_5.r.l.l) = true := by
  decide +kernel

#print axioms check011

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 95, 13, 89). -/
theorem check012 : tang2B cfg t2cfg 0 3626167139460792318 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_5.r.r.r.v).add T4_0.r.r.l.v).add T5_5.r.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_5.r.r.r T4_0.r.r.l T5_5.r.l.l) = true := by
  decide +kernel

#print axioms check012

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 97, 13, 89). -/
theorem check013 : tang2B cfg t2cfg 0 3621786650734010366 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_6.l.l.l.v).add T4_0.r.r.l.v).add T5_5.r.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_6.l.l.l T4_0.r.r.l T5_5.r.l.l) = true := by
  decide +kernel

#print axioms check013

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 1, 91, 7, 91). -/
theorem check014 : tang2B cfg t2cfg 0 3418240618026475070 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.l.v).add T3_5.r.l.r.v).add T4_0.l.r.r.v).add T5_5.r.l.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.l T3_5.r.l.r T4_0.l.r.r T5_5.r.l.r) = true := by
  decide +kernel

#print axioms check014

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 1, 93, 7, 91). -/
theorem check015 : tang2B cfg t2cfg 0 3508312786583498478 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.l.v).add T3_5.r.r.l.v).add T4_0.l.r.r.v).add T5_5.r.l.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.l T3_5.r.r.l T4_0.l.r.r T5_5.r.l.r) = true := by
  decide +kernel

#print axioms check015

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 93, 9, 91). -/
theorem check016 : tang2B cfg t2cfg 0 1946522607017090270 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_5.r.r.l.v).add T4_0.r.l.l.v).add T5_5.r.l.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_5.r.r.l T4_0.r.l.l T5_5.r.l.r) = true := by
  decide +kernel

#print axioms check016

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 95, 9, 91). -/
theorem check017 : tang2B cfg t2cfg 0 2041309305290038490 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_5.r.r.r.v).add T4_0.r.l.l.v).add T5_5.r.l.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_5.r.r.r T4_0.r.l.l T5_5.r.l.r) = true := by
  decide +kernel

#print axioms check017

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 1, 97, 9, 91). -/
theorem check018 : tang2B cfg t2cfg 0 3756226329918509054 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.l.v).add T3_6.l.l.l.v).add T4_0.r.l.l.v).add T5_5.r.l.r.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.l T3_6.l.l.l T4_0.r.l.l T5_5.r.l.r) = true := by
  decide +kernel

#print axioms check018

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 97, 11, 91). -/
theorem check019 : tang2B cfg t2cfg 0 3238668670775402318 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_6.l.l.l.v).add T4_0.r.l.r.v).add T5_5.r.l.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_6.l.l.l T4_0.r.l.r T5_5.r.l.r) = true := by
  decide +kernel

#print axioms check019

/-- Exact integer tangent check of the published seed-1 bin centred at (3, 1, 91, 13, 91). -/
theorem check020 : tang2B cfg t2cfg 0 3756137840263294622 (((((cfg.W0.add T1_0.l.l.r.v).add T2_0.l.l.l.v).add T3_5.r.l.r.v).add T4_0.r.r.l.v).add T5_5.r.l.r.v)
    (rowv cfg.W0 T1_0.l.l.r T2_0.l.l.l T3_5.r.l.r T4_0.r.r.l T5_5.r.l.r) = true := by
  decide +kernel

#print axioms check020

/-- Exact integer tangent check of the published seed-1 bin centred at (5, 3, 93, 13, 91). -/
theorem check021 : tang2B cfg t2cfg 0 3580559577349488638 (((((cfg.W0.add T1_0.l.r.l.v).add T2_0.l.l.r.v).add T3_5.r.r.l.v).add T4_0.r.r.l.v).add T5_5.r.l.r.v)
    (rowv cfg.W0 T1_0.l.r.l T2_0.l.l.r T3_5.r.r.l T4_0.r.r.l T5_5.r.l.r) = true := by
  decide +kernel

#print axioms check021

/-- Exact integer tangent check of the published seed-1 bin centred at (5, 3, 93, 15, 91). -/
theorem check022 : tang2B cfg t2cfg 0 3801446910574206974 (((((cfg.W0.add T1_0.l.r.l.v).add T2_0.l.l.r.v).add T3_5.r.r.l.v).add T4_0.r.r.r.v).add T5_5.r.l.r.v)
    (rowv cfg.W0 T1_0.l.r.l T2_0.l.l.r T3_5.r.r.l T4_0.r.r.r T5_5.r.l.r) = true := by
  decide +kernel

#print axioms check022

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 1, 93, 5, 93). -/
theorem check023 : tang2B cfg t2cfg 0 2022446084295072646 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.l.v).add T3_5.r.r.l.v).add T4_0.l.r.l.v).add T5_5.r.r.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.l T3_5.r.r.l T4_0.l.r.l T5_5.r.r.l) = true := by
  decide +kernel

#print axioms check023

/-- Exact integer tangent check of the published seed-1 bin centred at (1, 1, 93, 11, 93). -/
theorem check024 : tang2B cfg t2cfg 0 3485794152167222610 (((((cfg.W0.add T1_0.l.l.l.v).add T2_0.l.l.l.v).add T3_5.r.r.l.v).add T4_0.r.l.r.v).add T5_5.r.r.l.v)
    (rowv cfg.W0 T1_0.l.l.l T2_0.l.l.l T3_5.r.r.l T4_0.r.l.r T5_5.r.r.l) = true := by
  decide +kernel

#print axioms check024

/-- Exact integer tangent check of the published seed-1 bin centred at (11, 5, 95, 11, 93). -/
theorem check025 : tang2B cfg t2cfg 0 1986958246711565438 (((((cfg.W0.add T1_0.r.l.r.v).add T2_0.l.r.l.v).add T3_5.r.r.r.v).add T4_0.r.l.r.v).add T5_5.r.r.l.v)
    (rowv cfg.W0 T1_0.r.l.r T2_0.l.r.l T3_5.r.r.r T4_0.r.l.r T5_5.r.r.l) = true := by
  decide +kernel

#print axioms check025

run_cmd do
  for decl in [``check000, ``check001, ``check002, ``check003, ``check004, ``check005, ``check006, ``check007, ``check008, ``check009, ``check010, ``check011, ``check012, ``check013, ``check014, ``check015, ``check016, ``check017, ``check018, ``check019, ``check020, ``check021, ``check022, ``check023, ``check024, ``check025] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end NoFourMUBs.KernelAtlas.Seed1Check.Extra00
