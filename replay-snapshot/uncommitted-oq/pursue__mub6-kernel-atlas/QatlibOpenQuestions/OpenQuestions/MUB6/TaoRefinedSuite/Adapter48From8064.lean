module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From8064
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [8064,8448)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From8064

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_8064_8448

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell8064, cell8064_ok⟩, ⟨cell8065, cell8065_ok⟩, ⟨cell8066, cell8066_ok⟩, ⟨cell8067, cell8067_ok⟩, ⟨cell8068, cell8068_ok⟩, ⟨cell8069, cell8069_ok⟩, ⟨cell8070, cell8070_ok⟩, ⟨cell8071, cell8071_ok⟩, ⟨cell8072, cell8072_ok⟩, ⟨cell8073, cell8073_ok⟩, ⟨cell8074, cell8074_ok⟩, ⟨cell8075, cell8075_ok⟩],
  #[⟨cell8076, cell8076_ok⟩, ⟨cell8077, cell8077_ok⟩, ⟨cell8078, cell8078_ok⟩, ⟨cell8079, cell8079_ok⟩, ⟨cell8080, cell8080_ok⟩, ⟨cell8081, cell8081_ok⟩, ⟨cell8082, cell8082_ok⟩, ⟨cell8083, cell8083_ok⟩, ⟨cell8084, cell8084_ok⟩, ⟨cell8085, cell8085_ok⟩, ⟨cell8086, cell8086_ok⟩, ⟨cell8087, cell8087_ok⟩],
  #[⟨cell8088, cell8088_ok⟩, ⟨cell8089, cell8089_ok⟩, ⟨cell8090, cell8090_ok⟩, ⟨cell8091, cell8091_ok⟩, ⟨cell8092, cell8092_ok⟩, ⟨cell8093, cell8093_ok⟩, ⟨cell8094, cell8094_ok⟩, ⟨cell8095, cell8095_ok⟩, ⟨cell8096, cell8096_ok⟩, ⟨cell8097, cell8097_ok⟩, ⟨cell8098, cell8098_ok⟩, ⟨cell8099, cell8099_ok⟩],
  #[⟨cell8100, cell8100_ok⟩, ⟨cell8101, cell8101_ok⟩, ⟨cell8102, cell8102_ok⟩, ⟨cell8103, cell8103_ok⟩, ⟨cell8104, cell8104_ok⟩, ⟨cell8105, cell8105_ok⟩, ⟨cell8106, cell8106_ok⟩, ⟨cell8107, cell8107_ok⟩, ⟨cell8108, cell8108_ok⟩, ⟨cell8109, cell8109_ok⟩, ⟨cell8110, cell8110_ok⟩, ⟨cell8111, cell8111_ok⟩],
  #[⟨cell8112, cell8112_ok⟩, ⟨cell8113, cell8113_ok⟩, ⟨cell8114, cell8114_ok⟩, ⟨cell8115, cell8115_ok⟩, ⟨cell8116, cell8116_ok⟩, ⟨cell8117, cell8117_ok⟩, ⟨cell8118, cell8118_ok⟩, ⟨cell8119, cell8119_ok⟩, ⟨cell8120, cell8120_ok⟩, ⟨cell8121, cell8121_ok⟩, ⟨cell8122, cell8122_ok⟩, ⟨cell8123, cell8123_ok⟩],
  #[⟨cell8124, cell8124_ok⟩, ⟨cell8125, cell8125_ok⟩, ⟨cell8126, cell8126_ok⟩, ⟨cell8127, cell8127_ok⟩, ⟨cell8128, cell8128_ok⟩, ⟨cell8129, cell8129_ok⟩, ⟨cell8130, cell8130_ok⟩, ⟨cell8131, cell8131_ok⟩, ⟨cell8132, cell8132_ok⟩, ⟨cell8133, cell8133_ok⟩, ⟨cell8134, cell8134_ok⟩, ⟨cell8135, cell8135_ok⟩],
  #[⟨cell8136, cell8136_ok⟩, ⟨cell8137, cell8137_ok⟩, ⟨cell8138, cell8138_ok⟩, ⟨cell8139, cell8139_ok⟩, ⟨cell8140, cell8140_ok⟩, ⟨cell8141, cell8141_ok⟩, ⟨cell8142, cell8142_ok⟩, ⟨cell8143, cell8143_ok⟩, ⟨cell8144, cell8144_ok⟩, ⟨cell8145, cell8145_ok⟩, ⟨cell8146, cell8146_ok⟩, ⟨cell8147, cell8147_ok⟩],
  #[⟨cell8148, cell8148_ok⟩, ⟨cell8149, cell8149_ok⟩, ⟨cell8150, cell8150_ok⟩, ⟨cell8151, cell8151_ok⟩, ⟨cell8152, cell8152_ok⟩, ⟨cell8153, cell8153_ok⟩, ⟨cell8154, cell8154_ok⟩, ⟨cell8155, cell8155_ok⟩, ⟨cell8156, cell8156_ok⟩, ⟨cell8157, cell8157_ok⟩, ⟨cell8158, cell8158_ok⟩, ⟨cell8159, cell8159_ok⟩],
  #[⟨cell8160, cell8160_ok⟩, ⟨cell8161, cell8161_ok⟩, ⟨cell8162, cell8162_ok⟩, ⟨cell8163, cell8163_ok⟩, ⟨cell8164, cell8164_ok⟩, ⟨cell8165, cell8165_ok⟩, ⟨cell8166, cell8166_ok⟩, ⟨cell8167, cell8167_ok⟩, ⟨cell8168, cell8168_ok⟩, ⟨cell8169, cell8169_ok⟩, ⟨cell8170, cell8170_ok⟩, ⟨cell8171, cell8171_ok⟩],
  #[⟨cell8172, cell8172_ok⟩, ⟨cell8173, cell8173_ok⟩, ⟨cell8174, cell8174_ok⟩, ⟨cell8175, cell8175_ok⟩, ⟨cell8176, cell8176_ok⟩, ⟨cell8177, cell8177_ok⟩, ⟨cell8178, cell8178_ok⟩, ⟨cell8179, cell8179_ok⟩, ⟨cell8180, cell8180_ok⟩, ⟨cell8181, cell8181_ok⟩, ⟨cell8182, cell8182_ok⟩, ⟨cell8183, cell8183_ok⟩],
  #[⟨cell8184, cell8184_ok⟩, ⟨cell8185, cell8185_ok⟩, ⟨cell8186, cell8186_ok⟩, ⟨cell8187, cell8187_ok⟩, ⟨cell8188, cell8188_ok⟩, ⟨cell8189, cell8189_ok⟩, ⟨cell8190, cell8190_ok⟩, ⟨cell8191, cell8191_ok⟩, ⟨cell8192, cell8192_ok⟩, ⟨cell8193, cell8193_ok⟩, ⟨cell8194, cell8194_ok⟩, ⟨cell8195, cell8195_ok⟩],
  #[⟨cell8196, cell8196_ok⟩, ⟨cell8197, cell8197_ok⟩, ⟨cell8198, cell8198_ok⟩, ⟨cell8199, cell8199_ok⟩, ⟨cell8200, cell8200_ok⟩, ⟨cell8201, cell8201_ok⟩, ⟨cell8202, cell8202_ok⟩, ⟨cell8203, cell8203_ok⟩, ⟨cell8204, cell8204_ok⟩, ⟨cell8205, cell8205_ok⟩, ⟨cell8206, cell8206_ok⟩, ⟨cell8207, cell8207_ok⟩],
  #[⟨cell8208, cell8208_ok⟩, ⟨cell8209, cell8209_ok⟩, ⟨cell8210, cell8210_ok⟩, ⟨cell8211, cell8211_ok⟩, ⟨cell8212, cell8212_ok⟩, ⟨cell8213, cell8213_ok⟩, ⟨cell8214, cell8214_ok⟩, ⟨cell8215, cell8215_ok⟩, ⟨cell8216, cell8216_ok⟩, ⟨cell8217, cell8217_ok⟩, ⟨cell8218, cell8218_ok⟩, ⟨cell8219, cell8219_ok⟩],
  #[⟨cell8220, cell8220_ok⟩, ⟨cell8221, cell8221_ok⟩, ⟨cell8222, cell8222_ok⟩, ⟨cell8223, cell8223_ok⟩, ⟨cell8224, cell8224_ok⟩, ⟨cell8225, cell8225_ok⟩, ⟨cell8226, cell8226_ok⟩, ⟨cell8227, cell8227_ok⟩, ⟨cell8228, cell8228_ok⟩, ⟨cell8229, cell8229_ok⟩, ⟨cell8230, cell8230_ok⟩, ⟨cell8231, cell8231_ok⟩],
  #[⟨cell8232, cell8232_ok⟩, ⟨cell8233, cell8233_ok⟩, ⟨cell8234, cell8234_ok⟩, ⟨cell8235, cell8235_ok⟩, ⟨cell8236, cell8236_ok⟩, ⟨cell8237, cell8237_ok⟩, ⟨cell8238, cell8238_ok⟩, ⟨cell8239, cell8239_ok⟩, ⟨cell8240, cell8240_ok⟩, ⟨cell8241, cell8241_ok⟩, ⟨cell8242, cell8242_ok⟩, ⟨cell8243, cell8243_ok⟩],
  #[⟨cell8244, cell8244_ok⟩, ⟨cell8245, cell8245_ok⟩, ⟨cell8246, cell8246_ok⟩, ⟨cell8247, cell8247_ok⟩, ⟨cell8248, cell8248_ok⟩, ⟨cell8249, cell8249_ok⟩, ⟨cell8250, cell8250_ok⟩, ⟨cell8251, cell8251_ok⟩, ⟨cell8252, cell8252_ok⟩, ⟨cell8253, cell8253_ok⟩, ⟨cell8254, cell8254_ok⟩, ⟨cell8255, cell8255_ok⟩],
  #[⟨cell8256, cell8256_ok⟩, ⟨cell8257, cell8257_ok⟩, ⟨cell8258, cell8258_ok⟩, ⟨cell8259, cell8259_ok⟩, ⟨cell8260, cell8260_ok⟩, ⟨cell8261, cell8261_ok⟩, ⟨cell8262, cell8262_ok⟩, ⟨cell8263, cell8263_ok⟩, ⟨cell8264, cell8264_ok⟩, ⟨cell8265, cell8265_ok⟩, ⟨cell8266, cell8266_ok⟩, ⟨cell8267, cell8267_ok⟩],
  #[⟨cell8268, cell8268_ok⟩, ⟨cell8269, cell8269_ok⟩, ⟨cell8270, cell8270_ok⟩, ⟨cell8271, cell8271_ok⟩, ⟨cell8272, cell8272_ok⟩, ⟨cell8273, cell8273_ok⟩, ⟨cell8274, cell8274_ok⟩, ⟨cell8275, cell8275_ok⟩, ⟨cell8276, cell8276_ok⟩, ⟨cell8277, cell8277_ok⟩, ⟨cell8278, cell8278_ok⟩, ⟨cell8279, cell8279_ok⟩],
  #[⟨cell8280, cell8280_ok⟩, ⟨cell8281, cell8281_ok⟩, ⟨cell8282, cell8282_ok⟩, ⟨cell8283, cell8283_ok⟩, ⟨cell8284, cell8284_ok⟩, ⟨cell8285, cell8285_ok⟩, ⟨cell8286, cell8286_ok⟩, ⟨cell8287, cell8287_ok⟩, ⟨cell8288, cell8288_ok⟩, ⟨cell8289, cell8289_ok⟩, ⟨cell8290, cell8290_ok⟩, ⟨cell8291, cell8291_ok⟩],
  #[⟨cell8292, cell8292_ok⟩, ⟨cell8293, cell8293_ok⟩, ⟨cell8294, cell8294_ok⟩, ⟨cell8295, cell8295_ok⟩, ⟨cell8296, cell8296_ok⟩, ⟨cell8297, cell8297_ok⟩, ⟨cell8298, cell8298_ok⟩, ⟨cell8299, cell8299_ok⟩, ⟨cell8300, cell8300_ok⟩, ⟨cell8301, cell8301_ok⟩, ⟨cell8302, cell8302_ok⟩, ⟨cell8303, cell8303_ok⟩],
  #[⟨cell8304, cell8304_ok⟩, ⟨cell8305, cell8305_ok⟩, ⟨cell8306, cell8306_ok⟩, ⟨cell8307, cell8307_ok⟩, ⟨cell8308, cell8308_ok⟩, ⟨cell8309, cell8309_ok⟩, ⟨cell8310, cell8310_ok⟩, ⟨cell8311, cell8311_ok⟩, ⟨cell8312, cell8312_ok⟩, ⟨cell8313, cell8313_ok⟩, ⟨cell8314, cell8314_ok⟩, ⟨cell8315, cell8315_ok⟩],
  #[⟨cell8316, cell8316_ok⟩, ⟨cell8317, cell8317_ok⟩, ⟨cell8318, cell8318_ok⟩, ⟨cell8319, cell8319_ok⟩, ⟨cell8320, cell8320_ok⟩, ⟨cell8321, cell8321_ok⟩, ⟨cell8322, cell8322_ok⟩, ⟨cell8323, cell8323_ok⟩, ⟨cell8324, cell8324_ok⟩, ⟨cell8325, cell8325_ok⟩, ⟨cell8326, cell8326_ok⟩, ⟨cell8327, cell8327_ok⟩],
  #[⟨cell8328, cell8328_ok⟩, ⟨cell8329, cell8329_ok⟩, ⟨cell8330, cell8330_ok⟩, ⟨cell8331, cell8331_ok⟩, ⟨cell8332, cell8332_ok⟩, ⟨cell8333, cell8333_ok⟩, ⟨cell8334, cell8334_ok⟩, ⟨cell8335, cell8335_ok⟩, ⟨cell8336, cell8336_ok⟩, ⟨cell8337, cell8337_ok⟩, ⟨cell8338, cell8338_ok⟩, ⟨cell8339, cell8339_ok⟩],
  #[⟨cell8340, cell8340_ok⟩, ⟨cell8341, cell8341_ok⟩, ⟨cell8342, cell8342_ok⟩, ⟨cell8343, cell8343_ok⟩, ⟨cell8344, cell8344_ok⟩, ⟨cell8345, cell8345_ok⟩, ⟨cell8346, cell8346_ok⟩, ⟨cell8347, cell8347_ok⟩, ⟨cell8348, cell8348_ok⟩, ⟨cell8349, cell8349_ok⟩, ⟨cell8350, cell8350_ok⟩, ⟨cell8351, cell8351_ok⟩],
  #[⟨cell8352, cell8352_ok⟩, ⟨cell8353, cell8353_ok⟩, ⟨cell8354, cell8354_ok⟩, ⟨cell8355, cell8355_ok⟩, ⟨cell8356, cell8356_ok⟩, ⟨cell8357, cell8357_ok⟩, ⟨cell8358, cell8358_ok⟩, ⟨cell8359, cell8359_ok⟩, ⟨cell8360, cell8360_ok⟩, ⟨cell8361, cell8361_ok⟩, ⟨cell8362, cell8362_ok⟩, ⟨cell8363, cell8363_ok⟩],
  #[⟨cell8364, cell8364_ok⟩, ⟨cell8365, cell8365_ok⟩, ⟨cell8366, cell8366_ok⟩, ⟨cell8367, cell8367_ok⟩, ⟨cell8368, cell8368_ok⟩, ⟨cell8369, cell8369_ok⟩, ⟨cell8370, cell8370_ok⟩, ⟨cell8371, cell8371_ok⟩, ⟨cell8372, cell8372_ok⟩, ⟨cell8373, cell8373_ok⟩, ⟨cell8374, cell8374_ok⟩, ⟨cell8375, cell8375_ok⟩],
  #[⟨cell8376, cell8376_ok⟩, ⟨cell8377, cell8377_ok⟩, ⟨cell8378, cell8378_ok⟩, ⟨cell8379, cell8379_ok⟩, ⟨cell8380, cell8380_ok⟩, ⟨cell8381, cell8381_ok⟩, ⟨cell8382, cell8382_ok⟩, ⟨cell8383, cell8383_ok⟩, ⟨cell8384, cell8384_ok⟩, ⟨cell8385, cell8385_ok⟩, ⟨cell8386, cell8386_ok⟩, ⟨cell8387, cell8387_ok⟩],
  #[⟨cell8388, cell8388_ok⟩, ⟨cell8389, cell8389_ok⟩, ⟨cell8390, cell8390_ok⟩, ⟨cell8391, cell8391_ok⟩, ⟨cell8392, cell8392_ok⟩, ⟨cell8393, cell8393_ok⟩, ⟨cell8394, cell8394_ok⟩, ⟨cell8395, cell8395_ok⟩, ⟨cell8396, cell8396_ok⟩, ⟨cell8397, cell8397_ok⟩, ⟨cell8398, cell8398_ok⟩, ⟨cell8399, cell8399_ok⟩],
  #[⟨cell8400, cell8400_ok⟩, ⟨cell8401, cell8401_ok⟩, ⟨cell8402, cell8402_ok⟩, ⟨cell8403, cell8403_ok⟩, ⟨cell8404, cell8404_ok⟩, ⟨cell8405, cell8405_ok⟩, ⟨cell8406, cell8406_ok⟩, ⟨cell8407, cell8407_ok⟩, ⟨cell8408, cell8408_ok⟩, ⟨cell8409, cell8409_ok⟩, ⟨cell8410, cell8410_ok⟩, ⟨cell8411, cell8411_ok⟩],
  #[⟨cell8412, cell8412_ok⟩, ⟨cell8413, cell8413_ok⟩, ⟨cell8414, cell8414_ok⟩, ⟨cell8415, cell8415_ok⟩, ⟨cell8416, cell8416_ok⟩, ⟨cell8417, cell8417_ok⟩, ⟨cell8418, cell8418_ok⟩, ⟨cell8419, cell8419_ok⟩, ⟨cell8420, cell8420_ok⟩, ⟨cell8421, cell8421_ok⟩, ⟨cell8422, cell8422_ok⟩, ⟨cell8423, cell8423_ok⟩],
  #[⟨cell8424, cell8424_ok⟩, ⟨cell8425, cell8425_ok⟩, ⟨cell8426, cell8426_ok⟩, ⟨cell8427, cell8427_ok⟩, ⟨cell8428, cell8428_ok⟩, ⟨cell8429, cell8429_ok⟩, ⟨cell8430, cell8430_ok⟩, ⟨cell8431, cell8431_ok⟩, ⟨cell8432, cell8432_ok⟩, ⟨cell8433, cell8433_ok⟩, ⟨cell8434, cell8434_ok⟩, ⟨cell8435, cell8435_ok⟩],
  #[⟨cell8436, cell8436_ok⟩, ⟨cell8437, cell8437_ok⟩, ⟨cell8438, cell8438_ok⟩, ⟨cell8439, cell8439_ok⟩, ⟨cell8440, cell8440_ok⟩, ⟨cell8441, cell8441_ok⟩, ⟨cell8442, cell8442_ok⟩, ⟨cell8443, cell8443_ok⟩, ⟨cell8444, cell8444_ok⟩, ⟨cell8445, cell8445_ok⟩, ⟨cell8446, cell8446_ok⟩, ⟨cell8447, cell8447_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-8064
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell8064, cell8064_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok8064 : checkRange 8064 agrees 32 = true := by decide +kernel

private theorem ok8096 : checkRange 8096 agrees 32 = true := by decide +kernel

private theorem ok8128 : checkRange 8128 agrees 32 = true := by decide +kernel

private theorem ok8160 : checkRange 8160 agrees 32 = true := by decide +kernel

private theorem ok8192 : checkRange 8192 agrees 32 = true := by decide +kernel

private theorem ok8224 : checkRange 8224 agrees 32 = true := by decide +kernel

private theorem ok8256 : checkRange 8256 agrees 32 = true := by decide +kernel

private theorem ok8288 : checkRange 8288 agrees 32 = true := by decide +kernel

private theorem ok8320 : checkRange 8320 agrees 32 = true := by decide +kernel

private theorem ok8352 : checkRange 8352 agrees 32 = true := by decide +kernel

private theorem ok8384 : checkRange 8384 agrees 32 = true := by decide +kernel

private theorem ok8416 : checkRange 8416 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 8064 agrees 384 = true :=
  (checked_append 8064 agrees 192 192
    (checked_append 8064 agrees 96 96
    (checked_append 8064 agrees 32 64
    ok8064 (checked_append 8096 agrees 32 32
    ok8096 ok8128)) (checked_append 8160 agrees 32 64
    ok8160 (checked_append 8192 agrees 32 32
    ok8192 ok8224))) (checked_append 8256 agrees 96 96
    (checked_append 8256 agrees 32 64
    ok8256 (checked_append 8288 agrees 32 32
    ok8288 ok8320)) (checked_append 8352 agrees 32 64
    ok8352 (checked_append 8384 agrees 32 32
    ok8384 ok8416))))

theorem supply (j : Nat) (hlo : 8064 ≤ j) (hhi : j < 8448) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 8064 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From8064
end QatlibOpenQuestions.MUB6.TaoRefined
