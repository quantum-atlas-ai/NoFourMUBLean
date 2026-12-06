import MUB6Joint.Mixed.Group00FromCheckedRoots
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Whole
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group00
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group01
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group02
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group03
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group04
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group05
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group06
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group07
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group08
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group09
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group10
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group11
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group12
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group13
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group14
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group15
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group16
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group17
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group18
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group19
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group20
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group21
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group22
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group23
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group24
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.MixedFourier.SourceTube.Published
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open NoFourMUBs.StageC NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6 QatlibOpenQuestions.MUB6.FourierSeedReuse
open MUB6Joint.MixedFourier.SourceTube

/-- Each explicit source proof is stored together with the actual identifier and parameter witness it checks. -/
structure Row where
  entry : Fin 2775 × {s : Witness // s.check = true}
  fit : FourierTube.Fit
  accepted : FourierTube.checks entry.2.val fit = true

/-- All 97 Fourier affine records, paired with the directly checked tangent approximation at that same seed. -/
private def rows00 : List Row := [
  ⟨(2346,⟨FourierSeedReuse.Group00.seed2346,FourierSeedReuse.Group00.seed2346_checked⟩),FourierTube.Group00.fit2346,FourierTube.Group00.valid2346⟩,
  ⟨(2569,⟨FourierSeedReuse.Group00.seed2569,FourierSeedReuse.Group00.seed2569_checked⟩),FourierTube.Group00.fit2569,FourierTube.Group00.valid2569⟩,
  ⟨(2598,⟨FourierSeedReuse.Group00.seed2598,FourierSeedReuse.Group00.seed2598_checked⟩),FourierTube.Group00.fit2598,FourierTube.Group00.valid2598⟩,
  ⟨(2634,⟨FourierSeedReuse.Group00.seed2634,FourierSeedReuse.Group00.seed2634_checked⟩),FourierTube.Group00.fit2634,FourierTube.Group00.valid2634⟩]
private theorem entries00 : rows00.map Row.entry = FourierSeedReuse.Group00.records := rfl

private def rows01 : List Row := [
  ⟨(2649,⟨FourierSeedReuse.Group01.seed2649,FourierSeedReuse.Group01.seed2649_checked⟩),FourierTube.Group01.fit2649,FourierTube.Group01.valid2649⟩,
  ⟨(2656,⟨FourierSeedReuse.Group01.seed2656,FourierSeedReuse.Group01.seed2656_checked⟩),FourierTube.Group01.fit2656,FourierTube.Group01.valid2656⟩,
  ⟨(2657,⟨FourierSeedReuse.Group01.seed2657,FourierSeedReuse.Group01.seed2657_checked⟩),FourierTube.Group01.fit2657,FourierTube.Group01.valid2657⟩,
  ⟨(2662,⟨FourierSeedReuse.Group01.seed2662,FourierSeedReuse.Group01.seed2662_checked⟩),FourierTube.Group01.fit2662,FourierTube.Group01.valid2662⟩]
private theorem entries01 : rows01.map Row.entry = FourierSeedReuse.Group01.records := rfl

private def rows02 : List Row := [
  ⟨(2666,⟨FourierSeedReuse.Group02.seed2666,FourierSeedReuse.Group02.seed2666_checked⟩),FourierTube.Group02.fit2666,FourierTube.Group02.valid2666⟩,
  ⟨(2669,⟨FourierSeedReuse.Group02.seed2669,FourierSeedReuse.Group02.seed2669_checked⟩),FourierTube.Group02.fit2669,FourierTube.Group02.valid2669⟩,
  ⟨(2670,⟨FourierSeedReuse.Group02.seed2670,FourierSeedReuse.Group02.seed2670_checked⟩),FourierTube.Group02.fit2670,FourierTube.Group02.valid2670⟩,
  ⟨(2671,⟨FourierSeedReuse.Group02.seed2671,FourierSeedReuse.Group02.seed2671_checked⟩),FourierTube.Group02.fit2671,FourierTube.Group02.valid2671⟩]
private theorem entries02 : rows02.map Row.entry = FourierSeedReuse.Group02.records := rfl

private def rows03 : List Row := [
  ⟨(2677,⟨FourierSeedReuse.Group03.seed2677,FourierSeedReuse.Group03.seed2677_checked⟩),FourierTube.Group03.fit2677,FourierTube.Group03.valid2677⟩,
  ⟨(2678,⟨FourierSeedReuse.Group03.seed2678,FourierSeedReuse.Group03.seed2678_checked⟩),FourierTube.Group03.fit2678,FourierTube.Group03.valid2678⟩,
  ⟨(2679,⟨FourierSeedReuse.Group03.seed2679,FourierSeedReuse.Group03.seed2679_checked⟩),FourierTube.Group03.fit2679,FourierTube.Group03.valid2679⟩,
  ⟨(2680,⟨FourierSeedReuse.Group03.seed2680,FourierSeedReuse.Group03.seed2680_checked⟩),FourierTube.Group03.fit2680,FourierTube.Group03.valid2680⟩]
private theorem entries03 : rows03.map Row.entry = FourierSeedReuse.Group03.records := rfl

private def rows04 : List Row := [
  ⟨(2681,⟨FourierSeedReuse.Group04.seed2681,FourierSeedReuse.Group04.seed2681_checked⟩),FourierTube.Group04.fit2681,FourierTube.Group04.valid2681⟩,
  ⟨(2683,⟨FourierSeedReuse.Group04.seed2683,FourierSeedReuse.Group04.seed2683_checked⟩),FourierTube.Group04.fit2683,FourierTube.Group04.valid2683⟩,
  ⟨(2685,⟨FourierSeedReuse.Group04.seed2685,FourierSeedReuse.Group04.seed2685_checked⟩),FourierTube.Group04.fit2685,FourierTube.Group04.valid2685⟩,
  ⟨(2687,⟨FourierSeedReuse.Group04.seed2687,FourierSeedReuse.Group04.seed2687_checked⟩),FourierTube.Group04.fit2687,FourierTube.Group04.valid2687⟩]
private theorem entries04 : rows04.map Row.entry = FourierSeedReuse.Group04.records := rfl

private def rows05 : List Row := [
  ⟨(2688,⟨FourierSeedReuse.Group05.seed2688,FourierSeedReuse.Group05.seed2688_checked⟩),FourierTube.Group05.fit2688,FourierTube.Group05.valid2688⟩,
  ⟨(2689,⟨FourierSeedReuse.Group05.seed2689,FourierSeedReuse.Group05.seed2689_checked⟩),FourierTube.Group05.fit2689,FourierTube.Group05.valid2689⟩,
  ⟨(2690,⟨FourierSeedReuse.Group05.seed2690,FourierSeedReuse.Group05.seed2690_checked⟩),FourierTube.Group05.fit2690,FourierTube.Group05.valid2690⟩,
  ⟨(2692,⟨FourierSeedReuse.Group05.seed2692,FourierSeedReuse.Group05.seed2692_checked⟩),FourierTube.Group05.fit2692,FourierTube.Group05.valid2692⟩]
private theorem entries05 : rows05.map Row.entry = FourierSeedReuse.Group05.records := rfl

private def rows06 : List Row := [
  ⟨(2693,⟨FourierSeedReuse.Group06.seed2693,FourierSeedReuse.Group06.seed2693_checked⟩),FourierTube.Group06.fit2693,FourierTube.Group06.valid2693⟩,
  ⟨(2697,⟨FourierSeedReuse.Group06.seed2697,FourierSeedReuse.Group06.seed2697_checked⟩),FourierTube.Group06.fit2697,FourierTube.Group06.valid2697⟩,
  ⟨(2700,⟨FourierSeedReuse.Group06.seed2700,FourierSeedReuse.Group06.seed2700_checked⟩),FourierTube.Group06.fit2700,FourierTube.Group06.valid2700⟩,
  ⟨(2701,⟨FourierSeedReuse.Group06.seed2701,FourierSeedReuse.Group06.seed2701_checked⟩),FourierTube.Group06.fit2701,FourierTube.Group06.valid2701⟩]
private theorem entries06 : rows06.map Row.entry = FourierSeedReuse.Group06.records := rfl

private def rows07 : List Row := [
  ⟨(2702,⟨FourierSeedReuse.Group07.seed2702,FourierSeedReuse.Group07.seed2702_checked⟩),FourierTube.Group07.fit2702,FourierTube.Group07.valid2702⟩,
  ⟨(2703,⟨FourierSeedReuse.Group07.seed2703,FourierSeedReuse.Group07.seed2703_checked⟩),FourierTube.Group07.fit2703,FourierTube.Group07.valid2703⟩,
  ⟨(2706,⟨FourierSeedReuse.Group07.seed2706,FourierSeedReuse.Group07.seed2706_checked⟩),FourierTube.Group07.fit2706,FourierTube.Group07.valid2706⟩,
  ⟨(2708,⟨FourierSeedReuse.Group07.seed2708,FourierSeedReuse.Group07.seed2708_checked⟩),FourierTube.Group07.fit2708,FourierTube.Group07.valid2708⟩]
private theorem entries07 : rows07.map Row.entry = FourierSeedReuse.Group07.records := rfl

private def rows08 : List Row := [
  ⟨(2709,⟨FourierSeedReuse.Group08.seed2709,FourierSeedReuse.Group08.seed2709_checked⟩),FourierTube.Group08.fit2709,FourierTube.Group08.valid2709⟩,
  ⟨(2711,⟨FourierSeedReuse.Group08.seed2711,FourierSeedReuse.Group08.seed2711_checked⟩),FourierTube.Group08.fit2711,FourierTube.Group08.valid2711⟩,
  ⟨(2712,⟨FourierSeedReuse.Group08.seed2712,FourierSeedReuse.Group08.seed2712_checked⟩),FourierTube.Group08.fit2712,FourierTube.Group08.valid2712⟩,
  ⟨(2713,⟨FourierSeedReuse.Group08.seed2713,FourierSeedReuse.Group08.seed2713_checked⟩),FourierTube.Group08.fit2713,FourierTube.Group08.valid2713⟩]
private theorem entries08 : rows08.map Row.entry = FourierSeedReuse.Group08.records := rfl

private def rows09 : List Row := [
  ⟨(2714,⟨FourierSeedReuse.Group09.seed2714,FourierSeedReuse.Group09.seed2714_checked⟩),FourierTube.Group09.fit2714,FourierTube.Group09.valid2714⟩,
  ⟨(2715,⟨FourierSeedReuse.Group09.seed2715,FourierSeedReuse.Group09.seed2715_checked⟩),FourierTube.Group09.fit2715,FourierTube.Group09.valid2715⟩,
  ⟨(2716,⟨FourierSeedReuse.Group09.seed2716,FourierSeedReuse.Group09.seed2716_checked⟩),FourierTube.Group09.fit2716,FourierTube.Group09.valid2716⟩,
  ⟨(2717,⟨FourierSeedReuse.Group09.seed2717,FourierSeedReuse.Group09.seed2717_checked⟩),FourierTube.Group09.fit2717,FourierTube.Group09.valid2717⟩]
private theorem entries09 : rows09.map Row.entry = FourierSeedReuse.Group09.records := rfl

private def rows10 : List Row := [
  ⟨(2718,⟨FourierSeedReuse.Group10.seed2718,FourierSeedReuse.Group10.seed2718_checked⟩),FourierTube.Group10.fit2718,FourierTube.Group10.valid2718⟩,
  ⟨(2719,⟨FourierSeedReuse.Group10.seed2719,FourierSeedReuse.Group10.seed2719_checked⟩),FourierTube.Group10.fit2719,FourierTube.Group10.valid2719⟩,
  ⟨(2720,⟨FourierSeedReuse.Group10.seed2720,FourierSeedReuse.Group10.seed2720_checked⟩),FourierTube.Group10.fit2720,FourierTube.Group10.valid2720⟩,
  ⟨(2721,⟨FourierSeedReuse.Group10.seed2721,FourierSeedReuse.Group10.seed2721_checked⟩),FourierTube.Group10.fit2721,FourierTube.Group10.valid2721⟩]
private theorem entries10 : rows10.map Row.entry = FourierSeedReuse.Group10.records := rfl

private def rows11 : List Row := [
  ⟨(2722,⟨FourierSeedReuse.Group11.seed2722,FourierSeedReuse.Group11.seed2722_checked⟩),FourierTube.Group11.fit2722,FourierTube.Group11.valid2722⟩,
  ⟨(2723,⟨FourierSeedReuse.Group11.seed2723,FourierSeedReuse.Group11.seed2723_checked⟩),FourierTube.Group11.fit2723,FourierTube.Group11.valid2723⟩,
  ⟨(2724,⟨FourierSeedReuse.Group11.seed2724,FourierSeedReuse.Group11.seed2724_checked⟩),FourierTube.Group11.fit2724,FourierTube.Group11.valid2724⟩,
  ⟨(2725,⟨FourierSeedReuse.Group11.seed2725,FourierSeedReuse.Group11.seed2725_checked⟩),FourierTube.Group11.fit2725,FourierTube.Group11.valid2725⟩]
private theorem entries11 : rows11.map Row.entry = FourierSeedReuse.Group11.records := rfl

private def rows12 : List Row := [
  ⟨(2726,⟨FourierSeedReuse.Group12.seed2726,FourierSeedReuse.Group12.seed2726_checked⟩),FourierTube.Group12.fit2726,FourierTube.Group12.valid2726⟩,
  ⟨(2727,⟨FourierSeedReuse.Group12.seed2727,FourierSeedReuse.Group12.seed2727_checked⟩),FourierTube.Group12.fit2727,FourierTube.Group12.valid2727⟩,
  ⟨(2728,⟨FourierSeedReuse.Group12.seed2728,FourierSeedReuse.Group12.seed2728_checked⟩),FourierTube.Group12.fit2728,FourierTube.Group12.valid2728⟩,
  ⟨(2729,⟨FourierSeedReuse.Group12.seed2729,FourierSeedReuse.Group12.seed2729_checked⟩),FourierTube.Group12.fit2729,FourierTube.Group12.valid2729⟩]
private theorem entries12 : rows12.map Row.entry = FourierSeedReuse.Group12.records := rfl

private def rows13 : List Row := [
  ⟨(2730,⟨FourierSeedReuse.Group13.seed2730,FourierSeedReuse.Group13.seed2730_checked⟩),FourierTube.Group13.fit2730,FourierTube.Group13.valid2730⟩,
  ⟨(2731,⟨FourierSeedReuse.Group13.seed2731,FourierSeedReuse.Group13.seed2731_checked⟩),FourierTube.Group13.fit2731,FourierTube.Group13.valid2731⟩,
  ⟨(2732,⟨FourierSeedReuse.Group13.seed2732,FourierSeedReuse.Group13.seed2732_checked⟩),FourierTube.Group13.fit2732,FourierTube.Group13.valid2732⟩,
  ⟨(2733,⟨FourierSeedReuse.Group13.seed2733,FourierSeedReuse.Group13.seed2733_checked⟩),FourierTube.Group13.fit2733,FourierTube.Group13.valid2733⟩]
private theorem entries13 : rows13.map Row.entry = FourierSeedReuse.Group13.records := rfl

private def rows14 : List Row := [
  ⟨(2734,⟨FourierSeedReuse.Group14.seed2734,FourierSeedReuse.Group14.seed2734_checked⟩),FourierTube.Group14.fit2734,FourierTube.Group14.valid2734⟩,
  ⟨(2735,⟨FourierSeedReuse.Group14.seed2735,FourierSeedReuse.Group14.seed2735_checked⟩),FourierTube.Group14.fit2735,FourierTube.Group14.valid2735⟩,
  ⟨(2736,⟨FourierSeedReuse.Group14.seed2736,FourierSeedReuse.Group14.seed2736_checked⟩),FourierTube.Group14.fit2736,FourierTube.Group14.valid2736⟩,
  ⟨(2737,⟨FourierSeedReuse.Group14.seed2737,FourierSeedReuse.Group14.seed2737_checked⟩),FourierTube.Group14.fit2737,FourierTube.Group14.valid2737⟩]
private theorem entries14 : rows14.map Row.entry = FourierSeedReuse.Group14.records := rfl

private def rows15 : List Row := [
  ⟨(2738,⟨FourierSeedReuse.Group15.seed2738,FourierSeedReuse.Group15.seed2738_checked⟩),FourierTube.Group15.fit2738,FourierTube.Group15.valid2738⟩,
  ⟨(2739,⟨FourierSeedReuse.Group15.seed2739,FourierSeedReuse.Group15.seed2739_checked⟩),FourierTube.Group15.fit2739,FourierTube.Group15.valid2739⟩,
  ⟨(2740,⟨FourierSeedReuse.Group15.seed2740,FourierSeedReuse.Group15.seed2740_checked⟩),FourierTube.Group15.fit2740,FourierTube.Group15.valid2740⟩,
  ⟨(2741,⟨FourierSeedReuse.Group15.seed2741,FourierSeedReuse.Group15.seed2741_checked⟩),FourierTube.Group15.fit2741,FourierTube.Group15.valid2741⟩]
private theorem entries15 : rows15.map Row.entry = FourierSeedReuse.Group15.records := rfl

private def rows16 : List Row := [
  ⟨(2742,⟨FourierSeedReuse.Group16.seed2742,FourierSeedReuse.Group16.seed2742_checked⟩),FourierTube.Group16.fit2742,FourierTube.Group16.valid2742⟩,
  ⟨(2743,⟨FourierSeedReuse.Group16.seed2743,FourierSeedReuse.Group16.seed2743_checked⟩),FourierTube.Group16.fit2743,FourierTube.Group16.valid2743⟩,
  ⟨(2744,⟨FourierSeedReuse.Group16.seed2744,FourierSeedReuse.Group16.seed2744_checked⟩),FourierTube.Group16.fit2744,FourierTube.Group16.valid2744⟩,
  ⟨(2745,⟨FourierSeedReuse.Group16.seed2745,FourierSeedReuse.Group16.seed2745_checked⟩),FourierTube.Group16.fit2745,FourierTube.Group16.valid2745⟩]
private theorem entries16 : rows16.map Row.entry = FourierSeedReuse.Group16.records := rfl

private def rows17 : List Row := [
  ⟨(2746,⟨FourierSeedReuse.Group17.seed2746,FourierSeedReuse.Group17.seed2746_checked⟩),FourierTube.Group17.fit2746,FourierTube.Group17.valid2746⟩,
  ⟨(2747,⟨FourierSeedReuse.Group17.seed2747,FourierSeedReuse.Group17.seed2747_checked⟩),FourierTube.Group17.fit2747,FourierTube.Group17.valid2747⟩,
  ⟨(2748,⟨FourierSeedReuse.Group17.seed2748,FourierSeedReuse.Group17.seed2748_checked⟩),FourierTube.Group17.fit2748,FourierTube.Group17.valid2748⟩,
  ⟨(2749,⟨FourierSeedReuse.Group17.seed2749,FourierSeedReuse.Group17.seed2749_checked⟩),FourierTube.Group17.fit2749,FourierTube.Group17.valid2749⟩]
private theorem entries17 : rows17.map Row.entry = FourierSeedReuse.Group17.records := rfl

private def rows18 : List Row := [
  ⟨(2750,⟨FourierSeedReuse.Group18.seed2750,FourierSeedReuse.Group18.seed2750_checked⟩),FourierTube.Group18.fit2750,FourierTube.Group18.valid2750⟩,
  ⟨(2751,⟨FourierSeedReuse.Group18.seed2751,FourierSeedReuse.Group18.seed2751_checked⟩),FourierTube.Group18.fit2751,FourierTube.Group18.valid2751⟩,
  ⟨(2752,⟨FourierSeedReuse.Group18.seed2752,FourierSeedReuse.Group18.seed2752_checked⟩),FourierTube.Group18.fit2752,FourierTube.Group18.valid2752⟩,
  ⟨(2753,⟨FourierSeedReuse.Group18.seed2753,FourierSeedReuse.Group18.seed2753_checked⟩),FourierTube.Group18.fit2753,FourierTube.Group18.valid2753⟩]
private theorem entries18 : rows18.map Row.entry = FourierSeedReuse.Group18.records := rfl

private def rows19 : List Row := [
  ⟨(2754,⟨FourierSeedReuse.Group19.seed2754,FourierSeedReuse.Group19.seed2754_checked⟩),FourierTube.Group19.fit2754,FourierTube.Group19.valid2754⟩,
  ⟨(2755,⟨FourierSeedReuse.Group19.seed2755,FourierSeedReuse.Group19.seed2755_checked⟩),FourierTube.Group19.fit2755,FourierTube.Group19.valid2755⟩,
  ⟨(2756,⟨FourierSeedReuse.Group19.seed2756,FourierSeedReuse.Group19.seed2756_checked⟩),FourierTube.Group19.fit2756,FourierTube.Group19.valid2756⟩,
  ⟨(2757,⟨FourierSeedReuse.Group19.seed2757,FourierSeedReuse.Group19.seed2757_checked⟩),FourierTube.Group19.fit2757,FourierTube.Group19.valid2757⟩]
private theorem entries19 : rows19.map Row.entry = FourierSeedReuse.Group19.records := rfl

private def rows20 : List Row := [
  ⟨(2758,⟨FourierSeedReuse.Group20.seed2758,FourierSeedReuse.Group20.seed2758_checked⟩),FourierTube.Group20.fit2758,FourierTube.Group20.valid2758⟩,
  ⟨(2759,⟨FourierSeedReuse.Group20.seed2759,FourierSeedReuse.Group20.seed2759_checked⟩),FourierTube.Group20.fit2759,FourierTube.Group20.valid2759⟩,
  ⟨(2760,⟨FourierSeedReuse.Group20.seed2760,FourierSeedReuse.Group20.seed2760_checked⟩),FourierTube.Group20.fit2760,FourierTube.Group20.valid2760⟩,
  ⟨(2761,⟨FourierSeedReuse.Group20.seed2761,FourierSeedReuse.Group20.seed2761_checked⟩),FourierTube.Group20.fit2761,FourierTube.Group20.valid2761⟩]
private theorem entries20 : rows20.map Row.entry = FourierSeedReuse.Group20.records := rfl

private def rows21 : List Row := [
  ⟨(2762,⟨FourierSeedReuse.Group21.seed2762,FourierSeedReuse.Group21.seed2762_checked⟩),FourierTube.Group21.fit2762,FourierTube.Group21.valid2762⟩,
  ⟨(2763,⟨FourierSeedReuse.Group21.seed2763,FourierSeedReuse.Group21.seed2763_checked⟩),FourierTube.Group21.fit2763,FourierTube.Group21.valid2763⟩,
  ⟨(2764,⟨FourierSeedReuse.Group21.seed2764,FourierSeedReuse.Group21.seed2764_checked⟩),FourierTube.Group21.fit2764,FourierTube.Group21.valid2764⟩,
  ⟨(2765,⟨FourierSeedReuse.Group21.seed2765,FourierSeedReuse.Group21.seed2765_checked⟩),FourierTube.Group21.fit2765,FourierTube.Group21.valid2765⟩]
private theorem entries21 : rows21.map Row.entry = FourierSeedReuse.Group21.records := rfl

private def rows22 : List Row := [
  ⟨(2766,⟨FourierSeedReuse.Group22.seed2766,FourierSeedReuse.Group22.seed2766_checked⟩),FourierTube.Group22.fit2766,FourierTube.Group22.valid2766⟩,
  ⟨(2767,⟨FourierSeedReuse.Group22.seed2767,FourierSeedReuse.Group22.seed2767_checked⟩),FourierTube.Group22.fit2767,FourierTube.Group22.valid2767⟩,
  ⟨(2768,⟨FourierSeedReuse.Group22.seed2768,FourierSeedReuse.Group22.seed2768_checked⟩),FourierTube.Group22.fit2768,FourierTube.Group22.valid2768⟩,
  ⟨(2769,⟨FourierSeedReuse.Group22.seed2769,FourierSeedReuse.Group22.seed2769_checked⟩),FourierTube.Group22.fit2769,FourierTube.Group22.valid2769⟩]
private theorem entries22 : rows22.map Row.entry = FourierSeedReuse.Group22.records := rfl

private def rows23 : List Row := [
  ⟨(2770,⟨FourierSeedReuse.Group23.seed2770,FourierSeedReuse.Group23.seed2770_checked⟩),FourierTube.Group23.fit2770,FourierTube.Group23.valid2770⟩,
  ⟨(2771,⟨FourierSeedReuse.Group23.seed2771,FourierSeedReuse.Group23.seed2771_checked⟩),FourierTube.Group23.fit2771,FourierTube.Group23.valid2771⟩,
  ⟨(2772,⟨FourierSeedReuse.Group23.seed2772,FourierSeedReuse.Group23.seed2772_checked⟩),FourierTube.Group23.fit2772,FourierTube.Group23.valid2772⟩,
  ⟨(2773,⟨FourierSeedReuse.Group23.seed2773,FourierSeedReuse.Group23.seed2773_checked⟩),FourierTube.Group23.fit2773,FourierTube.Group23.valid2773⟩]
private theorem entries23 : rows23.map Row.entry = FourierSeedReuse.Group23.records := rfl

private def rows24 : List Row := [
  ⟨(2774,⟨FourierSeedReuse.Group24.seed2774,FourierSeedReuse.Group24.seed2774_checked⟩),FourierTube.Group24.fit2774,FourierTube.Group24.valid2774⟩]
private theorem entries24 : rows24.map Row.entry = FourierSeedReuse.Group24.records := rfl

def original : List Row := [rows00, rows01, rows02, rows03, rows04, rows05, rows06, rows07, rows08, rows09, rows10, rows11, rows12, rows13, rows14, rows15, rows16, rows17, rows18, rows19, rows20, rows21, rows22, rows23, rows24].flatten

/-- Groupwise exact list transport avoids one giant reduction of all 97 witnesses. -/
theorem same_entries : original.map Row.entry = Whole.records := by
  unfold original Whole.records
  rw [List.map_flatten]
  simp only [List.map_cons,List.map_nil,entries00,entries01,entries02,entries03,entries04,entries05,entries06,entries07,entries08,entries09,entries10,entries11,entries12,entries13,entries14,entries15,entries16,entries17,entries18,entries19,entries20,entries21,entries22,entries23,entries24]

/-- Actual SC175 placement of every original Fourier source enclosure, including all original normal errors. -/
theorem original_placement (i : Fin Whole.records.length) : Placed (Whole.records.get i).2.val := by
  let j : Fin original.length := ⟨i.val,by simpa only [← same_entries,List.length_map] using i.isLt⟩
  have found : (original.get j).entry = Whole.records.get i := by
    simp only [← same_entries,List.get_eq_getElem,List.getElem_map]
    rfl
  rw [← found]
  exact placed_of_fit _ (original.get j).fit (original.get j).entry.2.property (original.get j).accepted

/-- The 97 original affine domains inherit quartet exclusion from the published SC175 root checks. -/
theorem all_exclude (roots : RootChecks) (i : Fin Whole.records.length) :
    let s := (Whole.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ s.radius →
      frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal → ¬ QuartetEdge (phaseMat Q) :=
  exclude_placed (UpperPairs.quartet_of_cover AuditCover.parameter_check
    (AuditCover.covered_at_bars roots)) _ (original_placement i)

#print axioms original_placement
#print axioms all_exclude
run_cmd do
  for decl in [``same_entries, ``original_placement, ``all_exclude] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier.SourceTube.Published
