module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level96From2304
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 96, indices [2304,2688)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter96From2304

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles96_2304_2688

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell2304, cell2304_ok⟩, ⟨cell2305, cell2305_ok⟩, ⟨cell2306, cell2306_ok⟩, ⟨cell2307, cell2307_ok⟩, ⟨cell2308, cell2308_ok⟩, ⟨cell2309, cell2309_ok⟩, ⟨cell2310, cell2310_ok⟩, ⟨cell2311, cell2311_ok⟩, ⟨cell2312, cell2312_ok⟩, ⟨cell2313, cell2313_ok⟩, ⟨cell2314, cell2314_ok⟩, ⟨cell2315, cell2315_ok⟩],
  #[⟨cell2316, cell2316_ok⟩, ⟨cell2317, cell2317_ok⟩, ⟨cell2318, cell2318_ok⟩, ⟨cell2319, cell2319_ok⟩, ⟨cell2320, cell2320_ok⟩, ⟨cell2321, cell2321_ok⟩, ⟨cell2322, cell2322_ok⟩, ⟨cell2323, cell2323_ok⟩, ⟨cell2324, cell2324_ok⟩, ⟨cell2325, cell2325_ok⟩, ⟨cell2326, cell2326_ok⟩, ⟨cell2327, cell2327_ok⟩],
  #[⟨cell2328, cell2328_ok⟩, ⟨cell2329, cell2329_ok⟩, ⟨cell2330, cell2330_ok⟩, ⟨cell2331, cell2331_ok⟩, ⟨cell2332, cell2332_ok⟩, ⟨cell2333, cell2333_ok⟩, ⟨cell2334, cell2334_ok⟩, ⟨cell2335, cell2335_ok⟩, ⟨cell2336, cell2336_ok⟩, ⟨cell2337, cell2337_ok⟩, ⟨cell2338, cell2338_ok⟩, ⟨cell2339, cell2339_ok⟩],
  #[⟨cell2340, cell2340_ok⟩, ⟨cell2341, cell2341_ok⟩, ⟨cell2342, cell2342_ok⟩, ⟨cell2343, cell2343_ok⟩, ⟨cell2344, cell2344_ok⟩, ⟨cell2345, cell2345_ok⟩, ⟨cell2346, cell2346_ok⟩, ⟨cell2347, cell2347_ok⟩, ⟨cell2348, cell2348_ok⟩, ⟨cell2349, cell2349_ok⟩, ⟨cell2350, cell2350_ok⟩, ⟨cell2351, cell2351_ok⟩],
  #[⟨cell2352, cell2352_ok⟩, ⟨cell2353, cell2353_ok⟩, ⟨cell2354, cell2354_ok⟩, ⟨cell2355, cell2355_ok⟩, ⟨cell2356, cell2356_ok⟩, ⟨cell2357, cell2357_ok⟩, ⟨cell2358, cell2358_ok⟩, ⟨cell2359, cell2359_ok⟩, ⟨cell2360, cell2360_ok⟩, ⟨cell2361, cell2361_ok⟩, ⟨cell2362, cell2362_ok⟩, ⟨cell2363, cell2363_ok⟩],
  #[⟨cell2364, cell2364_ok⟩, ⟨cell2365, cell2365_ok⟩, ⟨cell2366, cell2366_ok⟩, ⟨cell2367, cell2367_ok⟩, ⟨cell2368, cell2368_ok⟩, ⟨cell2369, cell2369_ok⟩, ⟨cell2370, cell2370_ok⟩, ⟨cell2371, cell2371_ok⟩, ⟨cell2372, cell2372_ok⟩, ⟨cell2373, cell2373_ok⟩, ⟨cell2374, cell2374_ok⟩, ⟨cell2375, cell2375_ok⟩],
  #[⟨cell2376, cell2376_ok⟩, ⟨cell2377, cell2377_ok⟩, ⟨cell2378, cell2378_ok⟩, ⟨cell2379, cell2379_ok⟩, ⟨cell2380, cell2380_ok⟩, ⟨cell2381, cell2381_ok⟩, ⟨cell2382, cell2382_ok⟩, ⟨cell2383, cell2383_ok⟩, ⟨cell2384, cell2384_ok⟩, ⟨cell2385, cell2385_ok⟩, ⟨cell2386, cell2386_ok⟩, ⟨cell2387, cell2387_ok⟩],
  #[⟨cell2388, cell2388_ok⟩, ⟨cell2389, cell2389_ok⟩, ⟨cell2390, cell2390_ok⟩, ⟨cell2391, cell2391_ok⟩, ⟨cell2392, cell2392_ok⟩, ⟨cell2393, cell2393_ok⟩, ⟨cell2394, cell2394_ok⟩, ⟨cell2395, cell2395_ok⟩, ⟨cell2396, cell2396_ok⟩, ⟨cell2397, cell2397_ok⟩, ⟨cell2398, cell2398_ok⟩, ⟨cell2399, cell2399_ok⟩],
  #[⟨cell2400, cell2400_ok⟩, ⟨cell2401, cell2401_ok⟩, ⟨cell2402, cell2402_ok⟩, ⟨cell2403, cell2403_ok⟩, ⟨cell2404, cell2404_ok⟩, ⟨cell2405, cell2405_ok⟩, ⟨cell2406, cell2406_ok⟩, ⟨cell2407, cell2407_ok⟩, ⟨cell2408, cell2408_ok⟩, ⟨cell2409, cell2409_ok⟩, ⟨cell2410, cell2410_ok⟩, ⟨cell2411, cell2411_ok⟩],
  #[⟨cell2412, cell2412_ok⟩, ⟨cell2413, cell2413_ok⟩, ⟨cell2414, cell2414_ok⟩, ⟨cell2415, cell2415_ok⟩, ⟨cell2416, cell2416_ok⟩, ⟨cell2417, cell2417_ok⟩, ⟨cell2418, cell2418_ok⟩, ⟨cell2419, cell2419_ok⟩, ⟨cell2420, cell2420_ok⟩, ⟨cell2421, cell2421_ok⟩, ⟨cell2422, cell2422_ok⟩, ⟨cell2423, cell2423_ok⟩],
  #[⟨cell2424, cell2424_ok⟩, ⟨cell2425, cell2425_ok⟩, ⟨cell2426, cell2426_ok⟩, ⟨cell2427, cell2427_ok⟩, ⟨cell2428, cell2428_ok⟩, ⟨cell2429, cell2429_ok⟩, ⟨cell2430, cell2430_ok⟩, ⟨cell2431, cell2431_ok⟩, ⟨cell2432, cell2432_ok⟩, ⟨cell2433, cell2433_ok⟩, ⟨cell2434, cell2434_ok⟩, ⟨cell2435, cell2435_ok⟩],
  #[⟨cell2436, cell2436_ok⟩, ⟨cell2437, cell2437_ok⟩, ⟨cell2438, cell2438_ok⟩, ⟨cell2439, cell2439_ok⟩, ⟨cell2440, cell2440_ok⟩, ⟨cell2441, cell2441_ok⟩, ⟨cell2442, cell2442_ok⟩, ⟨cell2443, cell2443_ok⟩, ⟨cell2444, cell2444_ok⟩, ⟨cell2445, cell2445_ok⟩, ⟨cell2446, cell2446_ok⟩, ⟨cell2447, cell2447_ok⟩],
  #[⟨cell2448, cell2448_ok⟩, ⟨cell2449, cell2449_ok⟩, ⟨cell2450, cell2450_ok⟩, ⟨cell2451, cell2451_ok⟩, ⟨cell2452, cell2452_ok⟩, ⟨cell2453, cell2453_ok⟩, ⟨cell2454, cell2454_ok⟩, ⟨cell2455, cell2455_ok⟩, ⟨cell2456, cell2456_ok⟩, ⟨cell2457, cell2457_ok⟩, ⟨cell2458, cell2458_ok⟩, ⟨cell2459, cell2459_ok⟩],
  #[⟨cell2460, cell2460_ok⟩, ⟨cell2461, cell2461_ok⟩, ⟨cell2462, cell2462_ok⟩, ⟨cell2463, cell2463_ok⟩, ⟨cell2464, cell2464_ok⟩, ⟨cell2465, cell2465_ok⟩, ⟨cell2466, cell2466_ok⟩, ⟨cell2467, cell2467_ok⟩, ⟨cell2468, cell2468_ok⟩, ⟨cell2469, cell2469_ok⟩, ⟨cell2470, cell2470_ok⟩, ⟨cell2471, cell2471_ok⟩],
  #[⟨cell2472, cell2472_ok⟩, ⟨cell2473, cell2473_ok⟩, ⟨cell2474, cell2474_ok⟩, ⟨cell2475, cell2475_ok⟩, ⟨cell2476, cell2476_ok⟩, ⟨cell2477, cell2477_ok⟩, ⟨cell2478, cell2478_ok⟩, ⟨cell2479, cell2479_ok⟩, ⟨cell2480, cell2480_ok⟩, ⟨cell2481, cell2481_ok⟩, ⟨cell2482, cell2482_ok⟩, ⟨cell2483, cell2483_ok⟩],
  #[⟨cell2484, cell2484_ok⟩, ⟨cell2485, cell2485_ok⟩, ⟨cell2486, cell2486_ok⟩, ⟨cell2487, cell2487_ok⟩, ⟨cell2488, cell2488_ok⟩, ⟨cell2489, cell2489_ok⟩, ⟨cell2490, cell2490_ok⟩, ⟨cell2491, cell2491_ok⟩, ⟨cell2492, cell2492_ok⟩, ⟨cell2493, cell2493_ok⟩, ⟨cell2494, cell2494_ok⟩, ⟨cell2495, cell2495_ok⟩],
  #[⟨cell2496, cell2496_ok⟩, ⟨cell2497, cell2497_ok⟩, ⟨cell2498, cell2498_ok⟩, ⟨cell2499, cell2499_ok⟩, ⟨cell2500, cell2500_ok⟩, ⟨cell2501, cell2501_ok⟩, ⟨cell2502, cell2502_ok⟩, ⟨cell2503, cell2503_ok⟩, ⟨cell2504, cell2504_ok⟩, ⟨cell2505, cell2505_ok⟩, ⟨cell2506, cell2506_ok⟩, ⟨cell2507, cell2507_ok⟩],
  #[⟨cell2508, cell2508_ok⟩, ⟨cell2509, cell2509_ok⟩, ⟨cell2510, cell2510_ok⟩, ⟨cell2511, cell2511_ok⟩, ⟨cell2512, cell2512_ok⟩, ⟨cell2513, cell2513_ok⟩, ⟨cell2514, cell2514_ok⟩, ⟨cell2515, cell2515_ok⟩, ⟨cell2516, cell2516_ok⟩, ⟨cell2517, cell2517_ok⟩, ⟨cell2518, cell2518_ok⟩, ⟨cell2519, cell2519_ok⟩],
  #[⟨cell2520, cell2520_ok⟩, ⟨cell2521, cell2521_ok⟩, ⟨cell2522, cell2522_ok⟩, ⟨cell2523, cell2523_ok⟩, ⟨cell2524, cell2524_ok⟩, ⟨cell2525, cell2525_ok⟩, ⟨cell2526, cell2526_ok⟩, ⟨cell2527, cell2527_ok⟩, ⟨cell2528, cell2528_ok⟩, ⟨cell2529, cell2529_ok⟩, ⟨cell2530, cell2530_ok⟩, ⟨cell2531, cell2531_ok⟩],
  #[⟨cell2532, cell2532_ok⟩, ⟨cell2533, cell2533_ok⟩, ⟨cell2534, cell2534_ok⟩, ⟨cell2535, cell2535_ok⟩, ⟨cell2536, cell2536_ok⟩, ⟨cell2537, cell2537_ok⟩, ⟨cell2538, cell2538_ok⟩, ⟨cell2539, cell2539_ok⟩, ⟨cell2540, cell2540_ok⟩, ⟨cell2541, cell2541_ok⟩, ⟨cell2542, cell2542_ok⟩, ⟨cell2543, cell2543_ok⟩],
  #[⟨cell2544, cell2544_ok⟩, ⟨cell2545, cell2545_ok⟩, ⟨cell2546, cell2546_ok⟩, ⟨cell2547, cell2547_ok⟩, ⟨cell2548, cell2548_ok⟩, ⟨cell2549, cell2549_ok⟩, ⟨cell2550, cell2550_ok⟩, ⟨cell2551, cell2551_ok⟩, ⟨cell2552, cell2552_ok⟩, ⟨cell2553, cell2553_ok⟩, ⟨cell2554, cell2554_ok⟩, ⟨cell2555, cell2555_ok⟩],
  #[⟨cell2556, cell2556_ok⟩, ⟨cell2557, cell2557_ok⟩, ⟨cell2558, cell2558_ok⟩, ⟨cell2559, cell2559_ok⟩, ⟨cell2560, cell2560_ok⟩, ⟨cell2561, cell2561_ok⟩, ⟨cell2562, cell2562_ok⟩, ⟨cell2563, cell2563_ok⟩, ⟨cell2564, cell2564_ok⟩, ⟨cell2565, cell2565_ok⟩, ⟨cell2566, cell2566_ok⟩, ⟨cell2567, cell2567_ok⟩],
  #[⟨cell2568, cell2568_ok⟩, ⟨cell2569, cell2569_ok⟩, ⟨cell2570, cell2570_ok⟩, ⟨cell2571, cell2571_ok⟩, ⟨cell2572, cell2572_ok⟩, ⟨cell2573, cell2573_ok⟩, ⟨cell2574, cell2574_ok⟩, ⟨cell2575, cell2575_ok⟩, ⟨cell2576, cell2576_ok⟩, ⟨cell2577, cell2577_ok⟩, ⟨cell2578, cell2578_ok⟩, ⟨cell2579, cell2579_ok⟩],
  #[⟨cell2580, cell2580_ok⟩, ⟨cell2581, cell2581_ok⟩, ⟨cell2582, cell2582_ok⟩, ⟨cell2583, cell2583_ok⟩, ⟨cell2584, cell2584_ok⟩, ⟨cell2585, cell2585_ok⟩, ⟨cell2586, cell2586_ok⟩, ⟨cell2587, cell2587_ok⟩, ⟨cell2588, cell2588_ok⟩, ⟨cell2589, cell2589_ok⟩, ⟨cell2590, cell2590_ok⟩, ⟨cell2591, cell2591_ok⟩],
  #[⟨cell2592, cell2592_ok⟩, ⟨cell2593, cell2593_ok⟩, ⟨cell2594, cell2594_ok⟩, ⟨cell2595, cell2595_ok⟩, ⟨cell2596, cell2596_ok⟩, ⟨cell2597, cell2597_ok⟩, ⟨cell2598, cell2598_ok⟩, ⟨cell2599, cell2599_ok⟩, ⟨cell2600, cell2600_ok⟩, ⟨cell2601, cell2601_ok⟩, ⟨cell2602, cell2602_ok⟩, ⟨cell2603, cell2603_ok⟩],
  #[⟨cell2604, cell2604_ok⟩, ⟨cell2605, cell2605_ok⟩, ⟨cell2606, cell2606_ok⟩, ⟨cell2607, cell2607_ok⟩, ⟨cell2608, cell2608_ok⟩, ⟨cell2609, cell2609_ok⟩, ⟨cell2610, cell2610_ok⟩, ⟨cell2611, cell2611_ok⟩, ⟨cell2612, cell2612_ok⟩, ⟨cell2613, cell2613_ok⟩, ⟨cell2614, cell2614_ok⟩, ⟨cell2615, cell2615_ok⟩],
  #[⟨cell2616, cell2616_ok⟩, ⟨cell2617, cell2617_ok⟩, ⟨cell2618, cell2618_ok⟩, ⟨cell2619, cell2619_ok⟩, ⟨cell2620, cell2620_ok⟩, ⟨cell2621, cell2621_ok⟩, ⟨cell2622, cell2622_ok⟩, ⟨cell2623, cell2623_ok⟩, ⟨cell2624, cell2624_ok⟩, ⟨cell2625, cell2625_ok⟩, ⟨cell2626, cell2626_ok⟩, ⟨cell2627, cell2627_ok⟩],
  #[⟨cell2628, cell2628_ok⟩, ⟨cell2629, cell2629_ok⟩, ⟨cell2630, cell2630_ok⟩, ⟨cell2631, cell2631_ok⟩, ⟨cell2632, cell2632_ok⟩, ⟨cell2633, cell2633_ok⟩, ⟨cell2634, cell2634_ok⟩, ⟨cell2635, cell2635_ok⟩, ⟨cell2636, cell2636_ok⟩, ⟨cell2637, cell2637_ok⟩, ⟨cell2638, cell2638_ok⟩, ⟨cell2639, cell2639_ok⟩],
  #[⟨cell2640, cell2640_ok⟩, ⟨cell2641, cell2641_ok⟩, ⟨cell2642, cell2642_ok⟩, ⟨cell2643, cell2643_ok⟩, ⟨cell2644, cell2644_ok⟩, ⟨cell2645, cell2645_ok⟩, ⟨cell2646, cell2646_ok⟩, ⟨cell2647, cell2647_ok⟩, ⟨cell2648, cell2648_ok⟩, ⟨cell2649, cell2649_ok⟩, ⟨cell2650, cell2650_ok⟩, ⟨cell2651, cell2651_ok⟩],
  #[⟨cell2652, cell2652_ok⟩, ⟨cell2653, cell2653_ok⟩, ⟨cell2654, cell2654_ok⟩, ⟨cell2655, cell2655_ok⟩, ⟨cell2656, cell2656_ok⟩, ⟨cell2657, cell2657_ok⟩, ⟨cell2658, cell2658_ok⟩, ⟨cell2659, cell2659_ok⟩, ⟨cell2660, cell2660_ok⟩, ⟨cell2661, cell2661_ok⟩, ⟨cell2662, cell2662_ok⟩, ⟨cell2663, cell2663_ok⟩],
  #[⟨cell2664, cell2664_ok⟩, ⟨cell2665, cell2665_ok⟩, ⟨cell2666, cell2666_ok⟩, ⟨cell2667, cell2667_ok⟩, ⟨cell2668, cell2668_ok⟩, ⟨cell2669, cell2669_ok⟩, ⟨cell2670, cell2670_ok⟩, ⟨cell2671, cell2671_ok⟩, ⟨cell2672, cell2672_ok⟩, ⟨cell2673, cell2673_ok⟩, ⟨cell2674, cell2674_ok⟩, ⟨cell2675, cell2675_ok⟩],
  #[⟨cell2676, cell2676_ok⟩, ⟨cell2677, cell2677_ok⟩, ⟨cell2678, cell2678_ok⟩, ⟨cell2679, cell2679_ok⟩, ⟨cell2680, cell2680_ok⟩, ⟨cell2681, cell2681_ok⟩, ⟨cell2682, cell2682_ok⟩, ⟨cell2683, cell2683_ok⟩, ⟨cell2684, cell2684_ok⟩, ⟨cell2685, cell2685_ok⟩, ⟨cell2686, cell2686_ok⟩, ⟨cell2687, cell2687_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-2304
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell2304, cell2304_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 96) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i)

private theorem ok2304 : checkRange 2304 agrees 32 = true := by decide +kernel

private theorem ok2336 : checkRange 2336 agrees 32 = true := by decide +kernel

private theorem ok2368 : checkRange 2368 agrees 32 = true := by decide +kernel

private theorem ok2400 : checkRange 2400 agrees 32 = true := by decide +kernel

private theorem ok2432 : checkRange 2432 agrees 32 = true := by decide +kernel

private theorem ok2464 : checkRange 2464 agrees 32 = true := by decide +kernel

private theorem ok2496 : checkRange 2496 agrees 32 = true := by decide +kernel

private theorem ok2528 : checkRange 2528 agrees 32 = true := by decide +kernel

private theorem ok2560 : checkRange 2560 agrees 32 = true := by decide +kernel

private theorem ok2592 : checkRange 2592 agrees 32 = true := by decide +kernel

private theorem ok2624 : checkRange 2624 agrees 32 = true := by decide +kernel

private theorem ok2656 : checkRange 2656 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 2304 agrees 384 = true :=
  (checked_append 2304 agrees 192 192
    (checked_append 2304 agrees 96 96
    (checked_append 2304 agrees 32 64
    ok2304 (checked_append 2336 agrees 32 32
    ok2336 ok2368)) (checked_append 2400 agrees 32 64
    ok2400 (checked_append 2432 agrees 32 32
    ok2432 ok2464))) (checked_append 2496 agrees 96 96
    (checked_append 2496 agrees 32 64
    ok2496 (checked_append 2528 agrees 32 32
    ok2528 ok2560)) (checked_append 2592 agrees 32 64
    ok2592 (checked_append 2624 agrees 32 32
    ok2624 ok2656))))

theorem supply (j : Nat) (hlo : 2304 ≤ j) (hhi : j < 2688) :
    ∃ c : QuadraticCell, c.level = level96.m ∧ (∀ i, c.digits i = profileDigit level96 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 2304 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 96 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter96From2304
end QatlibOpenQuestions.MUB6.TaoRefined
