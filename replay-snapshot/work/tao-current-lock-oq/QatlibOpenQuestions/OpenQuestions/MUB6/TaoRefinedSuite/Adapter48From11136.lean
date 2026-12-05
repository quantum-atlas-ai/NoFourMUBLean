module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From11136
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [11136,11520)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From11136

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_11136_11520

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell11136, cell11136_ok⟩, ⟨cell11137, cell11137_ok⟩, ⟨cell11138, cell11138_ok⟩, ⟨cell11139, cell11139_ok⟩, ⟨cell11140, cell11140_ok⟩, ⟨cell11141, cell11141_ok⟩, ⟨cell11142, cell11142_ok⟩, ⟨cell11143, cell11143_ok⟩, ⟨cell11144, cell11144_ok⟩, ⟨cell11145, cell11145_ok⟩, ⟨cell11146, cell11146_ok⟩, ⟨cell11147, cell11147_ok⟩],
  #[⟨cell11148, cell11148_ok⟩, ⟨cell11149, cell11149_ok⟩, ⟨cell11150, cell11150_ok⟩, ⟨cell11151, cell11151_ok⟩, ⟨cell11152, cell11152_ok⟩, ⟨cell11153, cell11153_ok⟩, ⟨cell11154, cell11154_ok⟩, ⟨cell11155, cell11155_ok⟩, ⟨cell11156, cell11156_ok⟩, ⟨cell11157, cell11157_ok⟩, ⟨cell11158, cell11158_ok⟩, ⟨cell11159, cell11159_ok⟩],
  #[⟨cell11160, cell11160_ok⟩, ⟨cell11161, cell11161_ok⟩, ⟨cell11162, cell11162_ok⟩, ⟨cell11163, cell11163_ok⟩, ⟨cell11164, cell11164_ok⟩, ⟨cell11165, cell11165_ok⟩, ⟨cell11166, cell11166_ok⟩, ⟨cell11167, cell11167_ok⟩, ⟨cell11168, cell11168_ok⟩, ⟨cell11169, cell11169_ok⟩, ⟨cell11170, cell11170_ok⟩, ⟨cell11171, cell11171_ok⟩],
  #[⟨cell11172, cell11172_ok⟩, ⟨cell11173, cell11173_ok⟩, ⟨cell11174, cell11174_ok⟩, ⟨cell11175, cell11175_ok⟩, ⟨cell11176, cell11176_ok⟩, ⟨cell11177, cell11177_ok⟩, ⟨cell11178, cell11178_ok⟩, ⟨cell11179, cell11179_ok⟩, ⟨cell11180, cell11180_ok⟩, ⟨cell11181, cell11181_ok⟩, ⟨cell11182, cell11182_ok⟩, ⟨cell11183, cell11183_ok⟩],
  #[⟨cell11184, cell11184_ok⟩, ⟨cell11185, cell11185_ok⟩, ⟨cell11186, cell11186_ok⟩, ⟨cell11187, cell11187_ok⟩, ⟨cell11188, cell11188_ok⟩, ⟨cell11189, cell11189_ok⟩, ⟨cell11190, cell11190_ok⟩, ⟨cell11191, cell11191_ok⟩, ⟨cell11192, cell11192_ok⟩, ⟨cell11193, cell11193_ok⟩, ⟨cell11194, cell11194_ok⟩, ⟨cell11195, cell11195_ok⟩],
  #[⟨cell11196, cell11196_ok⟩, ⟨cell11197, cell11197_ok⟩, ⟨cell11198, cell11198_ok⟩, ⟨cell11199, cell11199_ok⟩, ⟨cell11200, cell11200_ok⟩, ⟨cell11201, cell11201_ok⟩, ⟨cell11202, cell11202_ok⟩, ⟨cell11203, cell11203_ok⟩, ⟨cell11204, cell11204_ok⟩, ⟨cell11205, cell11205_ok⟩, ⟨cell11206, cell11206_ok⟩, ⟨cell11207, cell11207_ok⟩],
  #[⟨cell11208, cell11208_ok⟩, ⟨cell11209, cell11209_ok⟩, ⟨cell11210, cell11210_ok⟩, ⟨cell11211, cell11211_ok⟩, ⟨cell11212, cell11212_ok⟩, ⟨cell11213, cell11213_ok⟩, ⟨cell11214, cell11214_ok⟩, ⟨cell11215, cell11215_ok⟩, ⟨cell11216, cell11216_ok⟩, ⟨cell11217, cell11217_ok⟩, ⟨cell11218, cell11218_ok⟩, ⟨cell11219, cell11219_ok⟩],
  #[⟨cell11220, cell11220_ok⟩, ⟨cell11221, cell11221_ok⟩, ⟨cell11222, cell11222_ok⟩, ⟨cell11223, cell11223_ok⟩, ⟨cell11224, cell11224_ok⟩, ⟨cell11225, cell11225_ok⟩, ⟨cell11226, cell11226_ok⟩, ⟨cell11227, cell11227_ok⟩, ⟨cell11228, cell11228_ok⟩, ⟨cell11229, cell11229_ok⟩, ⟨cell11230, cell11230_ok⟩, ⟨cell11231, cell11231_ok⟩],
  #[⟨cell11232, cell11232_ok⟩, ⟨cell11233, cell11233_ok⟩, ⟨cell11234, cell11234_ok⟩, ⟨cell11235, cell11235_ok⟩, ⟨cell11236, cell11236_ok⟩, ⟨cell11237, cell11237_ok⟩, ⟨cell11238, cell11238_ok⟩, ⟨cell11239, cell11239_ok⟩, ⟨cell11240, cell11240_ok⟩, ⟨cell11241, cell11241_ok⟩, ⟨cell11242, cell11242_ok⟩, ⟨cell11243, cell11243_ok⟩],
  #[⟨cell11244, cell11244_ok⟩, ⟨cell11245, cell11245_ok⟩, ⟨cell11246, cell11246_ok⟩, ⟨cell11247, cell11247_ok⟩, ⟨cell11248, cell11248_ok⟩, ⟨cell11249, cell11249_ok⟩, ⟨cell11250, cell11250_ok⟩, ⟨cell11251, cell11251_ok⟩, ⟨cell11252, cell11252_ok⟩, ⟨cell11253, cell11253_ok⟩, ⟨cell11254, cell11254_ok⟩, ⟨cell11255, cell11255_ok⟩],
  #[⟨cell11256, cell11256_ok⟩, ⟨cell11257, cell11257_ok⟩, ⟨cell11258, cell11258_ok⟩, ⟨cell11259, cell11259_ok⟩, ⟨cell11260, cell11260_ok⟩, ⟨cell11261, cell11261_ok⟩, ⟨cell11262, cell11262_ok⟩, ⟨cell11263, cell11263_ok⟩, ⟨cell11264, cell11264_ok⟩, ⟨cell11265, cell11265_ok⟩, ⟨cell11266, cell11266_ok⟩, ⟨cell11267, cell11267_ok⟩],
  #[⟨cell11268, cell11268_ok⟩, ⟨cell11269, cell11269_ok⟩, ⟨cell11270, cell11270_ok⟩, ⟨cell11271, cell11271_ok⟩, ⟨cell11272, cell11272_ok⟩, ⟨cell11273, cell11273_ok⟩, ⟨cell11274, cell11274_ok⟩, ⟨cell11275, cell11275_ok⟩, ⟨cell11276, cell11276_ok⟩, ⟨cell11277, cell11277_ok⟩, ⟨cell11278, cell11278_ok⟩, ⟨cell11279, cell11279_ok⟩],
  #[⟨cell11280, cell11280_ok⟩, ⟨cell11281, cell11281_ok⟩, ⟨cell11282, cell11282_ok⟩, ⟨cell11283, cell11283_ok⟩, ⟨cell11284, cell11284_ok⟩, ⟨cell11285, cell11285_ok⟩, ⟨cell11286, cell11286_ok⟩, ⟨cell11287, cell11287_ok⟩, ⟨cell11288, cell11288_ok⟩, ⟨cell11289, cell11289_ok⟩, ⟨cell11290, cell11290_ok⟩, ⟨cell11291, cell11291_ok⟩],
  #[⟨cell11292, cell11292_ok⟩, ⟨cell11293, cell11293_ok⟩, ⟨cell11294, cell11294_ok⟩, ⟨cell11295, cell11295_ok⟩, ⟨cell11296, cell11296_ok⟩, ⟨cell11297, cell11297_ok⟩, ⟨cell11298, cell11298_ok⟩, ⟨cell11299, cell11299_ok⟩, ⟨cell11300, cell11300_ok⟩, ⟨cell11301, cell11301_ok⟩, ⟨cell11302, cell11302_ok⟩, ⟨cell11303, cell11303_ok⟩],
  #[⟨cell11304, cell11304_ok⟩, ⟨cell11305, cell11305_ok⟩, ⟨cell11306, cell11306_ok⟩, ⟨cell11307, cell11307_ok⟩, ⟨cell11308, cell11308_ok⟩, ⟨cell11309, cell11309_ok⟩, ⟨cell11310, cell11310_ok⟩, ⟨cell11311, cell11311_ok⟩, ⟨cell11312, cell11312_ok⟩, ⟨cell11313, cell11313_ok⟩, ⟨cell11314, cell11314_ok⟩, ⟨cell11315, cell11315_ok⟩],
  #[⟨cell11316, cell11316_ok⟩, ⟨cell11317, cell11317_ok⟩, ⟨cell11318, cell11318_ok⟩, ⟨cell11319, cell11319_ok⟩, ⟨cell11320, cell11320_ok⟩, ⟨cell11321, cell11321_ok⟩, ⟨cell11322, cell11322_ok⟩, ⟨cell11323, cell11323_ok⟩, ⟨cell11324, cell11324_ok⟩, ⟨cell11325, cell11325_ok⟩, ⟨cell11326, cell11326_ok⟩, ⟨cell11327, cell11327_ok⟩],
  #[⟨cell11328, cell11328_ok⟩, ⟨cell11329, cell11329_ok⟩, ⟨cell11330, cell11330_ok⟩, ⟨cell11331, cell11331_ok⟩, ⟨cell11332, cell11332_ok⟩, ⟨cell11333, cell11333_ok⟩, ⟨cell11334, cell11334_ok⟩, ⟨cell11335, cell11335_ok⟩, ⟨cell11336, cell11336_ok⟩, ⟨cell11337, cell11337_ok⟩, ⟨cell11338, cell11338_ok⟩, ⟨cell11339, cell11339_ok⟩],
  #[⟨cell11340, cell11340_ok⟩, ⟨cell11341, cell11341_ok⟩, ⟨cell11342, cell11342_ok⟩, ⟨cell11343, cell11343_ok⟩, ⟨cell11344, cell11344_ok⟩, ⟨cell11345, cell11345_ok⟩, ⟨cell11346, cell11346_ok⟩, ⟨cell11347, cell11347_ok⟩, ⟨cell11348, cell11348_ok⟩, ⟨cell11349, cell11349_ok⟩, ⟨cell11350, cell11350_ok⟩, ⟨cell11351, cell11351_ok⟩],
  #[⟨cell11352, cell11352_ok⟩, ⟨cell11353, cell11353_ok⟩, ⟨cell11354, cell11354_ok⟩, ⟨cell11355, cell11355_ok⟩, ⟨cell11356, cell11356_ok⟩, ⟨cell11357, cell11357_ok⟩, ⟨cell11358, cell11358_ok⟩, ⟨cell11359, cell11359_ok⟩, ⟨cell11360, cell11360_ok⟩, ⟨cell11361, cell11361_ok⟩, ⟨cell11362, cell11362_ok⟩, ⟨cell11363, cell11363_ok⟩],
  #[⟨cell11364, cell11364_ok⟩, ⟨cell11365, cell11365_ok⟩, ⟨cell11366, cell11366_ok⟩, ⟨cell11367, cell11367_ok⟩, ⟨cell11368, cell11368_ok⟩, ⟨cell11369, cell11369_ok⟩, ⟨cell11370, cell11370_ok⟩, ⟨cell11371, cell11371_ok⟩, ⟨cell11372, cell11372_ok⟩, ⟨cell11373, cell11373_ok⟩, ⟨cell11374, cell11374_ok⟩, ⟨cell11375, cell11375_ok⟩],
  #[⟨cell11376, cell11376_ok⟩, ⟨cell11377, cell11377_ok⟩, ⟨cell11378, cell11378_ok⟩, ⟨cell11379, cell11379_ok⟩, ⟨cell11380, cell11380_ok⟩, ⟨cell11381, cell11381_ok⟩, ⟨cell11382, cell11382_ok⟩, ⟨cell11383, cell11383_ok⟩, ⟨cell11384, cell11384_ok⟩, ⟨cell11385, cell11385_ok⟩, ⟨cell11386, cell11386_ok⟩, ⟨cell11387, cell11387_ok⟩],
  #[⟨cell11388, cell11388_ok⟩, ⟨cell11389, cell11389_ok⟩, ⟨cell11390, cell11390_ok⟩, ⟨cell11391, cell11391_ok⟩, ⟨cell11392, cell11392_ok⟩, ⟨cell11393, cell11393_ok⟩, ⟨cell11394, cell11394_ok⟩, ⟨cell11395, cell11395_ok⟩, ⟨cell11396, cell11396_ok⟩, ⟨cell11397, cell11397_ok⟩, ⟨cell11398, cell11398_ok⟩, ⟨cell11399, cell11399_ok⟩],
  #[⟨cell11400, cell11400_ok⟩, ⟨cell11401, cell11401_ok⟩, ⟨cell11402, cell11402_ok⟩, ⟨cell11403, cell11403_ok⟩, ⟨cell11404, cell11404_ok⟩, ⟨cell11405, cell11405_ok⟩, ⟨cell11406, cell11406_ok⟩, ⟨cell11407, cell11407_ok⟩, ⟨cell11408, cell11408_ok⟩, ⟨cell11409, cell11409_ok⟩, ⟨cell11410, cell11410_ok⟩, ⟨cell11411, cell11411_ok⟩],
  #[⟨cell11412, cell11412_ok⟩, ⟨cell11413, cell11413_ok⟩, ⟨cell11414, cell11414_ok⟩, ⟨cell11415, cell11415_ok⟩, ⟨cell11416, cell11416_ok⟩, ⟨cell11417, cell11417_ok⟩, ⟨cell11418, cell11418_ok⟩, ⟨cell11419, cell11419_ok⟩, ⟨cell11420, cell11420_ok⟩, ⟨cell11421, cell11421_ok⟩, ⟨cell11422, cell11422_ok⟩, ⟨cell11423, cell11423_ok⟩],
  #[⟨cell11424, cell11424_ok⟩, ⟨cell11425, cell11425_ok⟩, ⟨cell11426, cell11426_ok⟩, ⟨cell11427, cell11427_ok⟩, ⟨cell11428, cell11428_ok⟩, ⟨cell11429, cell11429_ok⟩, ⟨cell11430, cell11430_ok⟩, ⟨cell11431, cell11431_ok⟩, ⟨cell11432, cell11432_ok⟩, ⟨cell11433, cell11433_ok⟩, ⟨cell11434, cell11434_ok⟩, ⟨cell11435, cell11435_ok⟩],
  #[⟨cell11436, cell11436_ok⟩, ⟨cell11437, cell11437_ok⟩, ⟨cell11438, cell11438_ok⟩, ⟨cell11439, cell11439_ok⟩, ⟨cell11440, cell11440_ok⟩, ⟨cell11441, cell11441_ok⟩, ⟨cell11442, cell11442_ok⟩, ⟨cell11443, cell11443_ok⟩, ⟨cell11444, cell11444_ok⟩, ⟨cell11445, cell11445_ok⟩, ⟨cell11446, cell11446_ok⟩, ⟨cell11447, cell11447_ok⟩],
  #[⟨cell11448, cell11448_ok⟩, ⟨cell11449, cell11449_ok⟩, ⟨cell11450, cell11450_ok⟩, ⟨cell11451, cell11451_ok⟩, ⟨cell11452, cell11452_ok⟩, ⟨cell11453, cell11453_ok⟩, ⟨cell11454, cell11454_ok⟩, ⟨cell11455, cell11455_ok⟩, ⟨cell11456, cell11456_ok⟩, ⟨cell11457, cell11457_ok⟩, ⟨cell11458, cell11458_ok⟩, ⟨cell11459, cell11459_ok⟩],
  #[⟨cell11460, cell11460_ok⟩, ⟨cell11461, cell11461_ok⟩, ⟨cell11462, cell11462_ok⟩, ⟨cell11463, cell11463_ok⟩, ⟨cell11464, cell11464_ok⟩, ⟨cell11465, cell11465_ok⟩, ⟨cell11466, cell11466_ok⟩, ⟨cell11467, cell11467_ok⟩, ⟨cell11468, cell11468_ok⟩, ⟨cell11469, cell11469_ok⟩, ⟨cell11470, cell11470_ok⟩, ⟨cell11471, cell11471_ok⟩],
  #[⟨cell11472, cell11472_ok⟩, ⟨cell11473, cell11473_ok⟩, ⟨cell11474, cell11474_ok⟩, ⟨cell11475, cell11475_ok⟩, ⟨cell11476, cell11476_ok⟩, ⟨cell11477, cell11477_ok⟩, ⟨cell11478, cell11478_ok⟩, ⟨cell11479, cell11479_ok⟩, ⟨cell11480, cell11480_ok⟩, ⟨cell11481, cell11481_ok⟩, ⟨cell11482, cell11482_ok⟩, ⟨cell11483, cell11483_ok⟩],
  #[⟨cell11484, cell11484_ok⟩, ⟨cell11485, cell11485_ok⟩, ⟨cell11486, cell11486_ok⟩, ⟨cell11487, cell11487_ok⟩, ⟨cell11488, cell11488_ok⟩, ⟨cell11489, cell11489_ok⟩, ⟨cell11490, cell11490_ok⟩, ⟨cell11491, cell11491_ok⟩, ⟨cell11492, cell11492_ok⟩, ⟨cell11493, cell11493_ok⟩, ⟨cell11494, cell11494_ok⟩, ⟨cell11495, cell11495_ok⟩],
  #[⟨cell11496, cell11496_ok⟩, ⟨cell11497, cell11497_ok⟩, ⟨cell11498, cell11498_ok⟩, ⟨cell11499, cell11499_ok⟩, ⟨cell11500, cell11500_ok⟩, ⟨cell11501, cell11501_ok⟩, ⟨cell11502, cell11502_ok⟩, ⟨cell11503, cell11503_ok⟩, ⟨cell11504, cell11504_ok⟩, ⟨cell11505, cell11505_ok⟩, ⟨cell11506, cell11506_ok⟩, ⟨cell11507, cell11507_ok⟩],
  #[⟨cell11508, cell11508_ok⟩, ⟨cell11509, cell11509_ok⟩, ⟨cell11510, cell11510_ok⟩, ⟨cell11511, cell11511_ok⟩, ⟨cell11512, cell11512_ok⟩, ⟨cell11513, cell11513_ok⟩, ⟨cell11514, cell11514_ok⟩, ⟨cell11515, cell11515_ok⟩, ⟨cell11516, cell11516_ok⟩, ⟨cell11517, cell11517_ok⟩, ⟨cell11518, cell11518_ok⟩, ⟨cell11519, cell11519_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-11136
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell11136, cell11136_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok11136 : checkRange 11136 agrees 32 = true := by decide +kernel

private theorem ok11168 : checkRange 11168 agrees 32 = true := by decide +kernel

private theorem ok11200 : checkRange 11200 agrees 32 = true := by decide +kernel

private theorem ok11232 : checkRange 11232 agrees 32 = true := by decide +kernel

private theorem ok11264 : checkRange 11264 agrees 32 = true := by decide +kernel

private theorem ok11296 : checkRange 11296 agrees 32 = true := by decide +kernel

private theorem ok11328 : checkRange 11328 agrees 32 = true := by decide +kernel

private theorem ok11360 : checkRange 11360 agrees 32 = true := by decide +kernel

private theorem ok11392 : checkRange 11392 agrees 32 = true := by decide +kernel

private theorem ok11424 : checkRange 11424 agrees 32 = true := by decide +kernel

private theorem ok11456 : checkRange 11456 agrees 32 = true := by decide +kernel

private theorem ok11488 : checkRange 11488 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 11136 agrees 384 = true :=
  (checked_append 11136 agrees 192 192
    (checked_append 11136 agrees 96 96
    (checked_append 11136 agrees 32 64
    ok11136 (checked_append 11168 agrees 32 32
    ok11168 ok11200)) (checked_append 11232 agrees 32 64
    ok11232 (checked_append 11264 agrees 32 32
    ok11264 ok11296))) (checked_append 11328 agrees 96 96
    (checked_append 11328 agrees 32 64
    ok11328 (checked_append 11360 agrees 32 32
    ok11360 ok11392)) (checked_append 11424 agrees 32 64
    ok11424 (checked_append 11456 agrees 32 32
    ok11456 ok11488))))

theorem supply (j : Nat) (hlo : 11136 ≤ j) (hhi : j < 11520) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 11136 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From11136
end QatlibOpenQuestions.MUB6.TaoRefined
