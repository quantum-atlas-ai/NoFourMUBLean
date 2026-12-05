module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From9216
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [9216,9600)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From9216

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_9216_9600

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell9216, cell9216_ok⟩, ⟨cell9217, cell9217_ok⟩, ⟨cell9218, cell9218_ok⟩, ⟨cell9219, cell9219_ok⟩, ⟨cell9220, cell9220_ok⟩, ⟨cell9221, cell9221_ok⟩, ⟨cell9222, cell9222_ok⟩, ⟨cell9223, cell9223_ok⟩, ⟨cell9224, cell9224_ok⟩, ⟨cell9225, cell9225_ok⟩, ⟨cell9226, cell9226_ok⟩, ⟨cell9227, cell9227_ok⟩],
  #[⟨cell9228, cell9228_ok⟩, ⟨cell9229, cell9229_ok⟩, ⟨cell9230, cell9230_ok⟩, ⟨cell9231, cell9231_ok⟩, ⟨cell9232, cell9232_ok⟩, ⟨cell9233, cell9233_ok⟩, ⟨cell9234, cell9234_ok⟩, ⟨cell9235, cell9235_ok⟩, ⟨cell9236, cell9236_ok⟩, ⟨cell9237, cell9237_ok⟩, ⟨cell9238, cell9238_ok⟩, ⟨cell9239, cell9239_ok⟩],
  #[⟨cell9240, cell9240_ok⟩, ⟨cell9241, cell9241_ok⟩, ⟨cell9242, cell9242_ok⟩, ⟨cell9243, cell9243_ok⟩, ⟨cell9244, cell9244_ok⟩, ⟨cell9245, cell9245_ok⟩, ⟨cell9246, cell9246_ok⟩, ⟨cell9247, cell9247_ok⟩, ⟨cell9248, cell9248_ok⟩, ⟨cell9249, cell9249_ok⟩, ⟨cell9250, cell9250_ok⟩, ⟨cell9251, cell9251_ok⟩],
  #[⟨cell9252, cell9252_ok⟩, ⟨cell9253, cell9253_ok⟩, ⟨cell9254, cell9254_ok⟩, ⟨cell9255, cell9255_ok⟩, ⟨cell9256, cell9256_ok⟩, ⟨cell9257, cell9257_ok⟩, ⟨cell9258, cell9258_ok⟩, ⟨cell9259, cell9259_ok⟩, ⟨cell9260, cell9260_ok⟩, ⟨cell9261, cell9261_ok⟩, ⟨cell9262, cell9262_ok⟩, ⟨cell9263, cell9263_ok⟩],
  #[⟨cell9264, cell9264_ok⟩, ⟨cell9265, cell9265_ok⟩, ⟨cell9266, cell9266_ok⟩, ⟨cell9267, cell9267_ok⟩, ⟨cell9268, cell9268_ok⟩, ⟨cell9269, cell9269_ok⟩, ⟨cell9270, cell9270_ok⟩, ⟨cell9271, cell9271_ok⟩, ⟨cell9272, cell9272_ok⟩, ⟨cell9273, cell9273_ok⟩, ⟨cell9274, cell9274_ok⟩, ⟨cell9275, cell9275_ok⟩],
  #[⟨cell9276, cell9276_ok⟩, ⟨cell9277, cell9277_ok⟩, ⟨cell9278, cell9278_ok⟩, ⟨cell9279, cell9279_ok⟩, ⟨cell9280, cell9280_ok⟩, ⟨cell9281, cell9281_ok⟩, ⟨cell9282, cell9282_ok⟩, ⟨cell9283, cell9283_ok⟩, ⟨cell9284, cell9284_ok⟩, ⟨cell9285, cell9285_ok⟩, ⟨cell9286, cell9286_ok⟩, ⟨cell9287, cell9287_ok⟩],
  #[⟨cell9288, cell9288_ok⟩, ⟨cell9289, cell9289_ok⟩, ⟨cell9290, cell9290_ok⟩, ⟨cell9291, cell9291_ok⟩, ⟨cell9292, cell9292_ok⟩, ⟨cell9293, cell9293_ok⟩, ⟨cell9294, cell9294_ok⟩, ⟨cell9295, cell9295_ok⟩, ⟨cell9296, cell9296_ok⟩, ⟨cell9297, cell9297_ok⟩, ⟨cell9298, cell9298_ok⟩, ⟨cell9299, cell9299_ok⟩],
  #[⟨cell9300, cell9300_ok⟩, ⟨cell9301, cell9301_ok⟩, ⟨cell9302, cell9302_ok⟩, ⟨cell9303, cell9303_ok⟩, ⟨cell9304, cell9304_ok⟩, ⟨cell9305, cell9305_ok⟩, ⟨cell9306, cell9306_ok⟩, ⟨cell9307, cell9307_ok⟩, ⟨cell9308, cell9308_ok⟩, ⟨cell9309, cell9309_ok⟩, ⟨cell9310, cell9310_ok⟩, ⟨cell9311, cell9311_ok⟩],
  #[⟨cell9312, cell9312_ok⟩, ⟨cell9313, cell9313_ok⟩, ⟨cell9314, cell9314_ok⟩, ⟨cell9315, cell9315_ok⟩, ⟨cell9316, cell9316_ok⟩, ⟨cell9317, cell9317_ok⟩, ⟨cell9318, cell9318_ok⟩, ⟨cell9319, cell9319_ok⟩, ⟨cell9320, cell9320_ok⟩, ⟨cell9321, cell9321_ok⟩, ⟨cell9322, cell9322_ok⟩, ⟨cell9323, cell9323_ok⟩],
  #[⟨cell9324, cell9324_ok⟩, ⟨cell9325, cell9325_ok⟩, ⟨cell9326, cell9326_ok⟩, ⟨cell9327, cell9327_ok⟩, ⟨cell9328, cell9328_ok⟩, ⟨cell9329, cell9329_ok⟩, ⟨cell9330, cell9330_ok⟩, ⟨cell9331, cell9331_ok⟩, ⟨cell9332, cell9332_ok⟩, ⟨cell9333, cell9333_ok⟩, ⟨cell9334, cell9334_ok⟩, ⟨cell9335, cell9335_ok⟩],
  #[⟨cell9336, cell9336_ok⟩, ⟨cell9337, cell9337_ok⟩, ⟨cell9338, cell9338_ok⟩, ⟨cell9339, cell9339_ok⟩, ⟨cell9340, cell9340_ok⟩, ⟨cell9341, cell9341_ok⟩, ⟨cell9342, cell9342_ok⟩, ⟨cell9343, cell9343_ok⟩, ⟨cell9344, cell9344_ok⟩, ⟨cell9345, cell9345_ok⟩, ⟨cell9346, cell9346_ok⟩, ⟨cell9347, cell9347_ok⟩],
  #[⟨cell9348, cell9348_ok⟩, ⟨cell9349, cell9349_ok⟩, ⟨cell9350, cell9350_ok⟩, ⟨cell9351, cell9351_ok⟩, ⟨cell9352, cell9352_ok⟩, ⟨cell9353, cell9353_ok⟩, ⟨cell9354, cell9354_ok⟩, ⟨cell9355, cell9355_ok⟩, ⟨cell9356, cell9356_ok⟩, ⟨cell9357, cell9357_ok⟩, ⟨cell9358, cell9358_ok⟩, ⟨cell9359, cell9359_ok⟩],
  #[⟨cell9360, cell9360_ok⟩, ⟨cell9361, cell9361_ok⟩, ⟨cell9362, cell9362_ok⟩, ⟨cell9363, cell9363_ok⟩, ⟨cell9364, cell9364_ok⟩, ⟨cell9365, cell9365_ok⟩, ⟨cell9366, cell9366_ok⟩, ⟨cell9367, cell9367_ok⟩, ⟨cell9368, cell9368_ok⟩, ⟨cell9369, cell9369_ok⟩, ⟨cell9370, cell9370_ok⟩, ⟨cell9371, cell9371_ok⟩],
  #[⟨cell9372, cell9372_ok⟩, ⟨cell9373, cell9373_ok⟩, ⟨cell9374, cell9374_ok⟩, ⟨cell9375, cell9375_ok⟩, ⟨cell9376, cell9376_ok⟩, ⟨cell9377, cell9377_ok⟩, ⟨cell9378, cell9378_ok⟩, ⟨cell9379, cell9379_ok⟩, ⟨cell9380, cell9380_ok⟩, ⟨cell9381, cell9381_ok⟩, ⟨cell9382, cell9382_ok⟩, ⟨cell9383, cell9383_ok⟩],
  #[⟨cell9384, cell9384_ok⟩, ⟨cell9385, cell9385_ok⟩, ⟨cell9386, cell9386_ok⟩, ⟨cell9387, cell9387_ok⟩, ⟨cell9388, cell9388_ok⟩, ⟨cell9389, cell9389_ok⟩, ⟨cell9390, cell9390_ok⟩, ⟨cell9391, cell9391_ok⟩, ⟨cell9392, cell9392_ok⟩, ⟨cell9393, cell9393_ok⟩, ⟨cell9394, cell9394_ok⟩, ⟨cell9395, cell9395_ok⟩],
  #[⟨cell9396, cell9396_ok⟩, ⟨cell9397, cell9397_ok⟩, ⟨cell9398, cell9398_ok⟩, ⟨cell9399, cell9399_ok⟩, ⟨cell9400, cell9400_ok⟩, ⟨cell9401, cell9401_ok⟩, ⟨cell9402, cell9402_ok⟩, ⟨cell9403, cell9403_ok⟩, ⟨cell9404, cell9404_ok⟩, ⟨cell9405, cell9405_ok⟩, ⟨cell9406, cell9406_ok⟩, ⟨cell9407, cell9407_ok⟩],
  #[⟨cell9408, cell9408_ok⟩, ⟨cell9409, cell9409_ok⟩, ⟨cell9410, cell9410_ok⟩, ⟨cell9411, cell9411_ok⟩, ⟨cell9412, cell9412_ok⟩, ⟨cell9413, cell9413_ok⟩, ⟨cell9414, cell9414_ok⟩, ⟨cell9415, cell9415_ok⟩, ⟨cell9416, cell9416_ok⟩, ⟨cell9417, cell9417_ok⟩, ⟨cell9418, cell9418_ok⟩, ⟨cell9419, cell9419_ok⟩],
  #[⟨cell9420, cell9420_ok⟩, ⟨cell9421, cell9421_ok⟩, ⟨cell9422, cell9422_ok⟩, ⟨cell9423, cell9423_ok⟩, ⟨cell9424, cell9424_ok⟩, ⟨cell9425, cell9425_ok⟩, ⟨cell9426, cell9426_ok⟩, ⟨cell9427, cell9427_ok⟩, ⟨cell9428, cell9428_ok⟩, ⟨cell9429, cell9429_ok⟩, ⟨cell9430, cell9430_ok⟩, ⟨cell9431, cell9431_ok⟩],
  #[⟨cell9432, cell9432_ok⟩, ⟨cell9433, cell9433_ok⟩, ⟨cell9434, cell9434_ok⟩, ⟨cell9435, cell9435_ok⟩, ⟨cell9436, cell9436_ok⟩, ⟨cell9437, cell9437_ok⟩, ⟨cell9438, cell9438_ok⟩, ⟨cell9439, cell9439_ok⟩, ⟨cell9440, cell9440_ok⟩, ⟨cell9441, cell9441_ok⟩, ⟨cell9442, cell9442_ok⟩, ⟨cell9443, cell9443_ok⟩],
  #[⟨cell9444, cell9444_ok⟩, ⟨cell9445, cell9445_ok⟩, ⟨cell9446, cell9446_ok⟩, ⟨cell9447, cell9447_ok⟩, ⟨cell9448, cell9448_ok⟩, ⟨cell9449, cell9449_ok⟩, ⟨cell9450, cell9450_ok⟩, ⟨cell9451, cell9451_ok⟩, ⟨cell9452, cell9452_ok⟩, ⟨cell9453, cell9453_ok⟩, ⟨cell9454, cell9454_ok⟩, ⟨cell9455, cell9455_ok⟩],
  #[⟨cell9456, cell9456_ok⟩, ⟨cell9457, cell9457_ok⟩, ⟨cell9458, cell9458_ok⟩, ⟨cell9459, cell9459_ok⟩, ⟨cell9460, cell9460_ok⟩, ⟨cell9461, cell9461_ok⟩, ⟨cell9462, cell9462_ok⟩, ⟨cell9463, cell9463_ok⟩, ⟨cell9464, cell9464_ok⟩, ⟨cell9465, cell9465_ok⟩, ⟨cell9466, cell9466_ok⟩, ⟨cell9467, cell9467_ok⟩],
  #[⟨cell9468, cell9468_ok⟩, ⟨cell9469, cell9469_ok⟩, ⟨cell9470, cell9470_ok⟩, ⟨cell9471, cell9471_ok⟩, ⟨cell9472, cell9472_ok⟩, ⟨cell9473, cell9473_ok⟩, ⟨cell9474, cell9474_ok⟩, ⟨cell9475, cell9475_ok⟩, ⟨cell9476, cell9476_ok⟩, ⟨cell9477, cell9477_ok⟩, ⟨cell9478, cell9478_ok⟩, ⟨cell9479, cell9479_ok⟩],
  #[⟨cell9480, cell9480_ok⟩, ⟨cell9481, cell9481_ok⟩, ⟨cell9482, cell9482_ok⟩, ⟨cell9483, cell9483_ok⟩, ⟨cell9484, cell9484_ok⟩, ⟨cell9485, cell9485_ok⟩, ⟨cell9486, cell9486_ok⟩, ⟨cell9487, cell9487_ok⟩, ⟨cell9488, cell9488_ok⟩, ⟨cell9489, cell9489_ok⟩, ⟨cell9490, cell9490_ok⟩, ⟨cell9491, cell9491_ok⟩],
  #[⟨cell9492, cell9492_ok⟩, ⟨cell9493, cell9493_ok⟩, ⟨cell9494, cell9494_ok⟩, ⟨cell9495, cell9495_ok⟩, ⟨cell9496, cell9496_ok⟩, ⟨cell9497, cell9497_ok⟩, ⟨cell9498, cell9498_ok⟩, ⟨cell9499, cell9499_ok⟩, ⟨cell9500, cell9500_ok⟩, ⟨cell9501, cell9501_ok⟩, ⟨cell9502, cell9502_ok⟩, ⟨cell9503, cell9503_ok⟩],
  #[⟨cell9504, cell9504_ok⟩, ⟨cell9505, cell9505_ok⟩, ⟨cell9506, cell9506_ok⟩, ⟨cell9507, cell9507_ok⟩, ⟨cell9508, cell9508_ok⟩, ⟨cell9509, cell9509_ok⟩, ⟨cell9510, cell9510_ok⟩, ⟨cell9511, cell9511_ok⟩, ⟨cell9512, cell9512_ok⟩, ⟨cell9513, cell9513_ok⟩, ⟨cell9514, cell9514_ok⟩, ⟨cell9515, cell9515_ok⟩],
  #[⟨cell9516, cell9516_ok⟩, ⟨cell9517, cell9517_ok⟩, ⟨cell9518, cell9518_ok⟩, ⟨cell9519, cell9519_ok⟩, ⟨cell9520, cell9520_ok⟩, ⟨cell9521, cell9521_ok⟩, ⟨cell9522, cell9522_ok⟩, ⟨cell9523, cell9523_ok⟩, ⟨cell9524, cell9524_ok⟩, ⟨cell9525, cell9525_ok⟩, ⟨cell9526, cell9526_ok⟩, ⟨cell9527, cell9527_ok⟩],
  #[⟨cell9528, cell9528_ok⟩, ⟨cell9529, cell9529_ok⟩, ⟨cell9530, cell9530_ok⟩, ⟨cell9531, cell9531_ok⟩, ⟨cell9532, cell9532_ok⟩, ⟨cell9533, cell9533_ok⟩, ⟨cell9534, cell9534_ok⟩, ⟨cell9535, cell9535_ok⟩, ⟨cell9536, cell9536_ok⟩, ⟨cell9537, cell9537_ok⟩, ⟨cell9538, cell9538_ok⟩, ⟨cell9539, cell9539_ok⟩],
  #[⟨cell9540, cell9540_ok⟩, ⟨cell9541, cell9541_ok⟩, ⟨cell9542, cell9542_ok⟩, ⟨cell9543, cell9543_ok⟩, ⟨cell9544, cell9544_ok⟩, ⟨cell9545, cell9545_ok⟩, ⟨cell9546, cell9546_ok⟩, ⟨cell9547, cell9547_ok⟩, ⟨cell9548, cell9548_ok⟩, ⟨cell9549, cell9549_ok⟩, ⟨cell9550, cell9550_ok⟩, ⟨cell9551, cell9551_ok⟩],
  #[⟨cell9552, cell9552_ok⟩, ⟨cell9553, cell9553_ok⟩, ⟨cell9554, cell9554_ok⟩, ⟨cell9555, cell9555_ok⟩, ⟨cell9556, cell9556_ok⟩, ⟨cell9557, cell9557_ok⟩, ⟨cell9558, cell9558_ok⟩, ⟨cell9559, cell9559_ok⟩, ⟨cell9560, cell9560_ok⟩, ⟨cell9561, cell9561_ok⟩, ⟨cell9562, cell9562_ok⟩, ⟨cell9563, cell9563_ok⟩],
  #[⟨cell9564, cell9564_ok⟩, ⟨cell9565, cell9565_ok⟩, ⟨cell9566, cell9566_ok⟩, ⟨cell9567, cell9567_ok⟩, ⟨cell9568, cell9568_ok⟩, ⟨cell9569, cell9569_ok⟩, ⟨cell9570, cell9570_ok⟩, ⟨cell9571, cell9571_ok⟩, ⟨cell9572, cell9572_ok⟩, ⟨cell9573, cell9573_ok⟩, ⟨cell9574, cell9574_ok⟩, ⟨cell9575, cell9575_ok⟩],
  #[⟨cell9576, cell9576_ok⟩, ⟨cell9577, cell9577_ok⟩, ⟨cell9578, cell9578_ok⟩, ⟨cell9579, cell9579_ok⟩, ⟨cell9580, cell9580_ok⟩, ⟨cell9581, cell9581_ok⟩, ⟨cell9582, cell9582_ok⟩, ⟨cell9583, cell9583_ok⟩, ⟨cell9584, cell9584_ok⟩, ⟨cell9585, cell9585_ok⟩, ⟨cell9586, cell9586_ok⟩, ⟨cell9587, cell9587_ok⟩],
  #[⟨cell9588, cell9588_ok⟩, ⟨cell9589, cell9589_ok⟩, ⟨cell9590, cell9590_ok⟩, ⟨cell9591, cell9591_ok⟩, ⟨cell9592, cell9592_ok⟩, ⟨cell9593, cell9593_ok⟩, ⟨cell9594, cell9594_ok⟩, ⟨cell9595, cell9595_ok⟩, ⟨cell9596, cell9596_ok⟩, ⟨cell9597, cell9597_ok⟩, ⟨cell9598, cell9598_ok⟩, ⟨cell9599, cell9599_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-9216
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell9216, cell9216_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok9216 : checkRange 9216 agrees 32 = true := by decide +kernel

private theorem ok9248 : checkRange 9248 agrees 32 = true := by decide +kernel

private theorem ok9280 : checkRange 9280 agrees 32 = true := by decide +kernel

private theorem ok9312 : checkRange 9312 agrees 32 = true := by decide +kernel

private theorem ok9344 : checkRange 9344 agrees 32 = true := by decide +kernel

private theorem ok9376 : checkRange 9376 agrees 32 = true := by decide +kernel

private theorem ok9408 : checkRange 9408 agrees 32 = true := by decide +kernel

private theorem ok9440 : checkRange 9440 agrees 32 = true := by decide +kernel

private theorem ok9472 : checkRange 9472 agrees 32 = true := by decide +kernel

private theorem ok9504 : checkRange 9504 agrees 32 = true := by decide +kernel

private theorem ok9536 : checkRange 9536 agrees 32 = true := by decide +kernel

private theorem ok9568 : checkRange 9568 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 9216 agrees 384 = true :=
  (checked_append 9216 agrees 192 192
    (checked_append 9216 agrees 96 96
    (checked_append 9216 agrees 32 64
    ok9216 (checked_append 9248 agrees 32 32
    ok9248 ok9280)) (checked_append 9312 agrees 32 64
    ok9312 (checked_append 9344 agrees 32 32
    ok9344 ok9376))) (checked_append 9408 agrees 96 96
    (checked_append 9408 agrees 32 64
    ok9408 (checked_append 9440 agrees 32 32
    ok9440 ok9472)) (checked_append 9504 agrees 32 64
    ok9504 (checked_append 9536 agrees 32 32
    ok9536 ok9568))))

theorem supply (j : Nat) (hlo : 9216 ≤ j) (hhi : j < 9600) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 9216 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From9216
end QatlibOpenQuestions.MUB6.TaoRefined
