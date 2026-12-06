import Seed2Geometry.OrdinaryLiteral
import KernelAtlas.Seed2Check.PhysicalPairs.Input
import KernelAtlas.Tangent2S
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed2Geometry
open NoFourMUBs.KernelAtlas

private theorem ordinaryLevel0 : LevelOK NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq 0 := by
  refine ⟨?_, ?_, ?_⟩
  · change ((((2449489743 : ℚ) / 1000000000) * (1 + (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (5 * ((1:ℚ)/192) * ((408248291 : ℚ) / 1000000000) + ((5726108409 : ℚ) / 549755813888)))) + ((36873 : ℚ) / 549755813888)) * (268435456:ℚ)) ^ 2 ≤ (554256316754622327:ℚ)
    exact OrdinaryLiteral.level0_0
  · change (325556818368577062:Nat) = 0 ∨ (0 ≤ (((1224744871 : ℚ) / 500000000) * (1 - (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (5 * ((1:ℚ)/192) * ((408248291 : ℚ) / 1000000000) + ((5726108409 : ℚ) / 549755813888)))) - ((36873 : ℚ) / 549755813888)) ∧ (325556818368577062:ℚ) ≤ ((((1224744871 : ℚ) / 500000000) * (1 - (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (5 * ((1:ℚ)/192) * ((408248291 : ℚ) / 1000000000) + ((5726108409 : ℚ) / 549755813888)))) - ((36873 : ℚ) / 549755813888)) * (268435456:ℚ)) ^ 2)
    exact OrdinaryLiteral.level0_1
  · change 6 * (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (((1000000001 : ℚ) / 1000000000) * (((2198484327 : ℚ) / 1000000000) * ((1:ℚ)/192)) + ((19148605601 : ℚ) / 1099511627776))) ^ 2 * (1048576:ℚ) ^ 2 ≤ (217012057425:ℚ)
    exact OrdinaryLiteral.level0_2

private theorem ordinaryLevel1 : LevelOK NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change ((((2449489743 : ℚ) / 1000000000) * (1 + (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (5 * ((2:ℚ)/192) * ((408248291 : ℚ) / 1000000000) + ((5726108409 : ℚ) / 549755813888)))) + ((36873 : ℚ) / 549755813888)) * (268435456:ℚ)) ^ 2 ≤ (621584927972353575:ℚ)
    exact OrdinaryLiteral.level1_0
  · change (277363610709474871:Nat) = 0 ∨ (0 ≤ (((1224744871 : ℚ) / 500000000) * (1 - (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (5 * ((2:ℚ)/192) * ((408248291 : ℚ) / 1000000000) + ((5726108409 : ℚ) / 549755813888)))) - ((36873 : ℚ) / 549755813888)) ∧ (277363610709474871:ℚ) ≤ ((((1224744871 : ℚ) / 500000000) * (1 - (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (5 * ((2:ℚ)/192) * ((408248291 : ℚ) / 1000000000) + ((5726108409 : ℚ) / 549755813888)))) - ((36873 : ℚ) / 549755813888)) * (268435456:ℚ)) ^ 2)
    exact OrdinaryLiteral.level1_1
  · change 6 * (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (((1000000001 : ℚ) / 1000000000) * (((2198484327 : ℚ) / 1000000000) * ((2:ℚ)/192)) + ((19148605601 : ℚ) / 1099511627776))) ^ 2 * (1048576:ℚ) ^ 2 ≤ (423326086819:ℚ)
    exact OrdinaryLiteral.level1_2

private theorem ordinaryLevel2 : LevelOK NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change ((((2449489743 : ℚ) / 1000000000) * (1 + (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (5 * ((4:ℚ)/192) * ((408248291 : ℚ) / 1000000000) + ((5726108409 : ℚ) / 549755813888)))) + ((36873 : ℚ) / 549755813888)) * (268435456:ℚ)) ^ 2 ≤ (767817344894184537:ℚ)
    exact OrdinaryLiteral.level2_0
  · change (192552389868187845:Nat) = 0 ∨ (0 ≤ (((1224744871 : ℚ) / 500000000) * (1 - (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (5 * ((4:ℚ)/192) * ((408248291 : ℚ) / 1000000000) + ((5726108409 : ℚ) / 549755813888)))) - ((36873 : ℚ) / 549755813888)) ∧ (192552389868187845:ℚ) ≤ ((((1224744871 : ℚ) / 500000000) * (1 - (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (5 * ((4:ℚ)/192) * ((408248291 : ℚ) / 1000000000) + ((5726108409 : ℚ) / 549755813888)))) - ((36873 : ℚ) / 549755813888)) * (268435456:ℚ)) ^ 2)
    exact OrdinaryLiteral.level2_1
  · change 6 * (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (((1000000001 : ℚ) / 1000000000) * (((2198484327 : ℚ) / 1000000000) * ((4:ℚ)/192)) + ((19148605601 : ℚ) / 1099511627776))) ^ 2 * (1048576:ℚ) ^ 2 ≤ (1040837348748:ℚ)
    exact OrdinaryLiteral.level2_2

private theorem ordinaryLevel3 : LevelOK NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq 3 := by
  refine ⟨?_, ?_, ?_⟩
  · change ((((2449489743 : ℚ) / 1000000000) * (1 + (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (5 * ((8:ℚ)/192) * ((408248291 : ℚ) / 1000000000) + ((5726108409 : ℚ) / 549755813888)))) + ((36873 : ℚ) / 549755813888)) * (268435456:ℚ)) ^ 2 ≤ (1106582956683320315:ℚ)
    exact OrdinaryLiteral.level3_0
  · change (69230726093283222:Nat) = 0 ∨ (0 ≤ (((1224744871 : ℚ) / 500000000) * (1 - (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (5 * ((8:ℚ)/192) * ((408248291 : ℚ) / 1000000000) + ((5726108409 : ℚ) / 549755813888)))) - ((36873 : ℚ) / 549755813888)) ∧ (69230726093283222:ℚ) ≤ ((((1224744871 : ℚ) / 500000000) * (1 - (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (5 * ((8:ℚ)/192) * ((408248291 : ℚ) / 1000000000) + ((5726108409 : ℚ) / 549755813888)))) - ((36873 : ℚ) / 549755813888)) * (268435456:ℚ)) ^ 2)
    exact OrdinaryLiteral.level3_1
  · change 6 * (2 * ((6283185307179586477 : ℚ) / 2000000000000000000) * (((1000000001 : ℚ) / 1000000000) * (((2198484327 : ℚ) / 1000000000) * ((8:ℚ)/192)) + ((19148605601 : ℚ) / 1099511627776))) ^ 2 * (1048576:ℚ) ^ 2 ≤ (3095392685165:ℚ)
    exact OrdinaryLiteral.level3_2

theorem ordinary_parameters : ParOK NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.cfg NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs.pq := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ordinaryLevel0, ordinaryLevel1, ordinaryLevel2, ordinaryLevel3⟩
  · change (31415926535897932385 : ℚ) / 10^19 ≤ ((6283185307179586477 : ℚ) / 2000000000000000000)
    exact OrdinaryLiteral.scalar_00
  · change 0 < ((1224744871 : ℚ) / 500000000)
    exact OrdinaryLiteral.scalar_01
  · change ((1224744871 : ℚ) / 500000000) ^ 2 ≤ 6
    exact OrdinaryLiteral.scalar_02
  · change 0 ≤ ((2449489743 : ℚ) / 1000000000)
    exact OrdinaryLiteral.scalar_03
  · change 6 ≤ ((2449489743 : ℚ) / 1000000000) ^ 2
    exact OrdinaryLiteral.scalar_04
  · change 0 ≤ ((408248291 : ℚ) / 1000000000)
    exact OrdinaryLiteral.scalar_05
  · change 1 ≤ 6 * ((408248291 : ℚ) / 1000000000) ^ 2
    exact OrdinaryLiteral.scalar_06
  · change 0 ≤ ((2198484327 : ℚ) / 1000000000)
    exact OrdinaryLiteral.scalar_07
  · change 29 ≤ 6 * ((2198484327 : ℚ) / 1000000000) ^ 2
    exact OrdinaryLiteral.scalar_08
  · change 0 ≤ ((5726108409 : ℚ) / 549755813888)
    exact OrdinaryLiteral.scalar_09
  · change 0 ≤ ((19148605601 : ℚ) / 1099511627776)
    exact OrdinaryLiteral.scalar_10
  · change 0 ≤ ((1000000001 : ℚ) / 1000000000)
    exact OrdinaryLiteral.scalar_11
  · change 0 ≤ ((12291 : ℚ) / 1099511627776)
    exact OrdinaryLiteral.scalar_12
  · change 6 * ((12291 : ℚ) / 1099511627776) ≤ ((36873 : ℚ) / 549755813888)
    exact OrdinaryLiteral.scalar_13
  · change 0 < (268435456:Nat)
    exact OrdinaryLiteral.scalar_14
  · change (432345564227567616:Nat) = 6 * (268435456:Nat)^2
    exact OrdinaryLiteral.scalar_15
  · change ((2449489743 : ℚ) / 1000000000) * (268435456:ℚ) ≤ (657529897:ℚ)
    exact OrdinaryLiteral.scalar_16
  · change 0 < (657529897:Nat)
    exact OrdinaryLiteral.scalar_17
  · change 0 < (1048576:Nat)
    exact OrdinaryLiteral.scalar_18
  · change ((36873 : ℚ) / 549755813888) * (1048576:ℚ) ≤ (1:ℚ)
    exact OrdinaryLiteral.scalar_19

run_cmd do
  for decl in [``ordinary_parameters] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.Seed2Geometry
