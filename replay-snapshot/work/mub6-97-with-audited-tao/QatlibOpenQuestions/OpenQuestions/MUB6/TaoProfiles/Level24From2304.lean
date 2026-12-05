module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_2304_2688

def cell2304 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 12, 12], ![12, 180, 252, 300, 300], 13089970/10^8, 175153841/10^8⟩
theorem cell2304_ok : cell2304.linearCheck = true ∨ cell2304.check = true :=
  Or.inl (by decide +kernel)

def cell2305 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 12, 13], ![12, 180, 252, 300, 324], 13089970/10^8, 153868194/10^8⟩
theorem cell2305_ok : cell2305.linearCheck = true ∨ cell2305.check = true :=
  Or.inl (by decide +kernel)

def cell2306 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 13, 13], ![12, 180, 252, 324, 324], 13089970/10^8, 134294234/10^8⟩
theorem cell2306_ok : cell2306.linearCheck = true ∨ cell2306.check = true :=
  Or.inl (by decide +kernel)

def cell2307 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 18, 18], ![12, 180, 252, 444, 444], 13089970/10^8, 109210345/10^8⟩
theorem cell2307_ok : cell2307.linearCheck = true ∨ cell2307.check = true :=
  Or.inl (by decide +kernel)

def cell2308 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 18, 19], ![12, 180, 252, 444, 468], 13089970/10^8, 129001250/10^8⟩
theorem cell2308_ok : cell2308.linearCheck = true ∨ cell2308.check = true :=
  Or.inl (by decide +kernel)

def cell2309 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 18, 20], ![12, 180, 252, 444, 492], 13089970/10^8, 146600151/10^8⟩
theorem cell2309_ok : cell2309.linearCheck = true ∨ cell2309.check = true :=
  Or.inl (by decide +kernel)

def cell2310 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 18, 21], ![12, 180, 252, 444, 516], 13089970/10^8, 161700976/10^8⟩
theorem cell2310_ok : cell2310.linearCheck = true ∨ cell2310.check = true :=
  Or.inl (by decide +kernel)

def cell2311 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 18, 22], ![12, 180, 252, 444, 540], 13089970/10^8, 174042682/10^8⟩
theorem cell2311_ok : cell2311.linearCheck = true ∨ cell2311.check = true :=
  Or.inl (by decide +kernel)

def cell2312 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 19, 19], ![12, 180, 252, 468, 468], 13089970/10^8, 150727279/10^8⟩
theorem cell2312_ok : cell2312.linearCheck = true ∨ cell2312.check = true :=
  Or.inl (by decide +kernel)

def cell2313 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 19, 20], ![12, 180, 252, 468, 492], 13089970/10^8, 169957404/10^8⟩
theorem cell2313_ok : cell2313.linearCheck = true ∨ cell2313.check = true :=
  Or.inl (by decide +kernel)

def cell2314 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 19, 21], ![12, 180, 252, 468, 516], 13089970/10^8, 186337019/10^8⟩
theorem cell2314_ok : cell2314.linearCheck = true ∨ cell2314.check = true :=
  Or.inr (by decide +kernel)

def cell2315 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 20, 20], ![12, 180, 252, 492, 492], 13089970/10^8, 190827914/10^8⟩
theorem cell2315_ok : cell2315.linearCheck = true ∨ cell2315.check = true :=
  Or.inr (by decide +kernel)

def cell2316 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 11, 12], ![12, 180, 276, 276, 300], 13089970/10^8, 180799715/10^8⟩
theorem cell2316_ok : cell2316.linearCheck = true ∨ cell2316.check = true :=
  Or.inr (by decide +kernel)

def cell2317 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 11, 13], ![12, 180, 276, 276, 324], 13089970/10^8, 159840324/10^8⟩
theorem cell2317_ok : cell2317.linearCheck = true ∨ cell2317.check = true :=
  Or.inl (by decide +kernel)

def cell2318 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 11, 14], ![12, 180, 276, 276, 348], 13089970/10^8, 136471006/10^8⟩
theorem cell2318_ok : cell2318.linearCheck = true ∨ cell2318.check = true :=
  Or.inl (by decide +kernel)

def cell2319 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 11, 15], ![12, 180, 276, 276, 372], 13089970/10^8, 111295354/10^8⟩
theorem cell2319_ok : cell2319.linearCheck = true ∨ cell2319.check = true :=
  Or.inl (by decide +kernel)

def cell2320 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 12, 12], ![12, 180, 276, 300, 300], 13089970/10^8, 164873995/10^8⟩
theorem cell2320_ok : cell2320.linearCheck = true ∨ cell2320.check = true :=
  Or.inl (by decide +kernel)

def cell2321 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 12, 13], ![12, 180, 276, 300, 324], 13089970/10^8, 146151810/10^8⟩
theorem cell2321_ok : cell2321.linearCheck = true ∨ cell2321.check = true :=
  Or.inl (by decide +kernel)

def cell2322 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 13, 13], ![12, 180, 276, 324, 324], 13089970/10^8, 130000906/10^8⟩
theorem cell2322_ok : cell2322.linearCheck = true ∨ cell2322.check = true :=
  Or.inl (by decide +kernel)

def cell2323 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 18, 18], ![12, 180, 276, 444, 444], 13089970/10^8, 118670497/10^8⟩
theorem cell2323_ok : cell2323.linearCheck = true ∨ cell2323.check = true :=
  Or.inl (by decide +kernel)

def cell2324 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 18, 19], ![12, 180, 276, 444, 468], 13089970/10^8, 134594304/10^8⟩
theorem cell2324_ok : cell2324.linearCheck = true ∨ cell2324.check = true :=
  Or.inl (by decide +kernel)

def cell2325 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 18, 20], ![12, 180, 276, 444, 492], 13089970/10^8, 148331201/10^8⟩
theorem cell2325_ok : cell2325.linearCheck = true ∨ cell2325.check = true :=
  Or.inl (by decide +kernel)

def cell2326 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 18, 21], ![12, 180, 276, 444, 516], 13089970/10^8, 159616360/10^8⟩
theorem cell2326_ok : cell2326.linearCheck = true ∨ cell2326.check = true :=
  Or.inl (by decide +kernel)

def cell2327 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 18, 22], ![12, 180, 276, 444, 540], 13089970/10^8, 168239434/10^8⟩
theorem cell2327_ok : cell2327.linearCheck = true ∨ cell2327.check = true :=
  Or.inl (by decide +kernel)

def cell2328 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 19, 19], ![12, 180, 276, 468, 468], 13089970/10^8, 153334709/10^8⟩
theorem cell2328_ok : cell2328.linearCheck = true ∨ cell2328.check = true :=
  Or.inl (by decide +kernel)

def cell2329 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 19, 20], ![12, 180, 276, 468, 492], 13089970/10^8, 169453760/10^8⟩
theorem cell2329_ok : cell2329.linearCheck = true ∨ cell2329.check = true :=
  Or.inl (by decide +kernel)

def cell2330 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 19, 21], ![12, 180, 276, 468, 516], 13089970/10^8, 182675061/10^8⟩
theorem cell2330_ok : cell2330.linearCheck = true ∨ cell2330.check = true :=
  Or.inr (by decide +kernel)

def cell2331 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 19, 22], ![12, 180, 276, 468, 540], 13089970/10^8, 192772057/10^8⟩
theorem cell2331_ok : cell2331.linearCheck = true ∨ cell2331.check = true :=
  Or.inr (by decide +kernel)

def cell2332 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 20, 20], ![12, 180, 276, 492, 492], 13089970/10^8, 187831273/10^8⟩
theorem cell2332_ok : cell2332.linearCheck = true ∨ cell2332.check = true :=
  Or.inr (by decide +kernel)

def cell2333 : QuadraticCell :=
  ⟨24, ![0, 7, 11, 20, 21], ![12, 180, 276, 492, 516], 13089970/10^8, 203107640/10^8⟩
theorem cell2333_ok : cell2333.linearCheck = true ∨ cell2333.check = true :=
  Or.inr (by decide +kernel)

def cell2334 : QuadraticCell :=
  ⟨24, ![0, 7, 12, 16, 20], ![12, 180, 300, 396, 492], 13089970/10^8, 115789634/10^8⟩
theorem cell2334_ok : cell2334.linearCheck = true ∨ cell2334.check = true :=
  Or.inl (by decide +kernel)

def cell2335 : QuadraticCell :=
  ⟨24, ![0, 7, 12, 16, 21], ![12, 180, 300, 396, 516], 13089970/10^8, 119471616/10^8⟩
theorem cell2335_ok : cell2335.linearCheck = true ∨ cell2335.check = true :=
  Or.inl (by decide +kernel)

def cell2336 : QuadraticCell :=
  ⟨24, ![0, 7, 12, 17, 20], ![12, 180, 300, 420, 492], 13089970/10^8, 139334660/10^8⟩
theorem cell2336_ok : cell2336.linearCheck = true ∨ cell2336.check = true :=
  Or.inl (by decide +kernel)

def cell2337 : QuadraticCell :=
  ⟨24, ![0, 7, 12, 17, 21], ![12, 180, 300, 420, 516], 13089970/10^8, 144782107/10^8⟩
theorem cell2337_ok : cell2337.linearCheck = true ∨ cell2337.check = true :=
  Or.inl (by decide +kernel)

def cell2338 : QuadraticCell :=
  ⟨24, ![0, 7, 12, 18, 18], ![12, 180, 300, 444, 444], 13089970/10^8, 137587594/10^8⟩
theorem cell2338_ok : cell2338.linearCheck = true ∨ cell2338.check = true :=
  Or.inl (by decide +kernel)

def cell2339 : QuadraticCell :=
  ⟨24, ![0, 7, 12, 18, 19], ![12, 180, 300, 444, 468], 13089970/10^8, 150367962/10^8⟩
theorem cell2339_ok : cell2339.linearCheck = true ∨ cell2339.check = true :=
  Or.inl (by decide +kernel)

def cell2340 : QuadraticCell :=
  ⟨24, ![0, 7, 12, 18, 20], ![12, 180, 300, 444, 492], 13089970/10^8, 160672210/10^8⟩
theorem cell2340_ok : cell2340.linearCheck = true ∨ cell2340.check = true :=
  Or.inl (by decide +kernel)

def cell2341 : QuadraticCell :=
  ⟨24, ![0, 7, 12, 18, 21], ![12, 180, 300, 444, 516], 13089970/10^8, 168306367/10^8⟩
theorem cell2341_ok : cell2341.linearCheck = true ∨ cell2341.check = true :=
  Or.inl (by decide +kernel)

def cell2342 : QuadraticCell :=
  ⟨24, ![0, 7, 12, 19, 19], ![12, 180, 300, 468, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell2342_ok : cell2342.linearCheck = true ∨ cell2342.check = true :=
  Or.inl (by decide +kernel)

def cell2343 : QuadraticCell :=
  ⟨24, ![0, 7, 12, 19, 20], ![12, 180, 300, 468, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell2343_ok : cell2343.linearCheck = true ∨ cell2343.check = true :=
  Or.inl (by decide +kernel)

def cell2344 : QuadraticCell :=
  ⟨24, ![0, 7, 12, 19, 21], ![12, 180, 300, 468, 516], 13089970/10^8, 189386026/10^8⟩
theorem cell2344_ok : cell2344.linearCheck = true ∨ cell2344.check = true :=
  Or.inr (by decide +kernel)

def cell2345 : QuadraticCell :=
  ⟨24, ![0, 7, 12, 20, 20], ![12, 180, 300, 492, 492], 13089970/10^8, 195089097/10^8⟩
theorem cell2345_ok : cell2345.linearCheck = true ∨ cell2345.check = true :=
  Or.inr (by decide +kernel)

def cell2346 : QuadraticCell :=
  ⟨24, ![0, 7, 13, 16, 20], ![12, 180, 324, 396, 492], 13089970/10^8, 138670124/10^8⟩
theorem cell2346_ok : cell2346.linearCheck = true ∨ cell2346.check = true :=
  Or.inl (by decide +kernel)

def cell2347 : QuadraticCell :=
  ⟨24, ![0, 7, 13, 16, 21], ![12, 180, 324, 396, 516], 13089970/10^8, 139334660/10^8⟩
theorem cell2347_ok : cell2347.linearCheck = true ∨ cell2347.check = true :=
  Or.inl (by decide +kernel)

def cell2348 : QuadraticCell :=
  ⟨24, ![0, 7, 13, 17, 20], ![12, 180, 324, 420, 492], 13089970/10^8, 160990046/10^8⟩
theorem cell2348_ok : cell2348.linearCheck = true ∨ cell2348.check = true :=
  Or.inl (by decide +kernel)

def cell2349 : QuadraticCell :=
  ⟨24, ![0, 7, 13, 17, 21], ![12, 180, 324, 420, 516], 13089970/10^8, 163658249/10^8⟩
theorem cell2349_ok : cell2349.linearCheck = true ∨ cell2349.check = true :=
  Or.inl (by decide +kernel)

def cell2350 : QuadraticCell :=
  ⟨24, ![0, 7, 13, 18, 18], ![12, 180, 324, 444, 444], 13089970/10^8, 161677200/10^8⟩
theorem cell2350_ok : cell2350.linearCheck = true ∨ cell2350.check = true :=
  Or.inl (by decide +kernel)

def cell2351 : QuadraticCell :=
  ⟨24, ![0, 7, 13, 18, 19], ![12, 180, 324, 444, 468], 13089970/10^8, 172683800/10^8⟩
theorem cell2351_ok : cell2351.linearCheck = true ∨ cell2351.check = true :=
  Or.inl (by decide +kernel)

def cell2352 : QuadraticCell :=
  ⟨24, ![0, 7, 13, 18, 20], ![12, 180, 324, 444, 492], 13089970/10^8, 180753889/10^8⟩
theorem cell2352_ok : cell2352.linearCheck = true ∨ cell2352.check = true :=
  Or.inr (by decide +kernel)

def cell2353 : QuadraticCell :=
  ⟨24, ![0, 7, 13, 18, 21], ![12, 180, 324, 444, 516], 13089970/10^8, 185747029/10^8⟩
theorem cell2353_ok : cell2353.linearCheck = true ∨ cell2353.check = true :=
  Or.inr (by decide +kernel)

def cell2354 : QuadraticCell :=
  ⟨24, ![0, 7, 13, 19, 19], ![12, 180, 324, 468, 468], 13089970/10^8, 186715933/10^8⟩
theorem cell2354_ok : cell2354.linearCheck = true ∨ cell2354.check = true :=
  Or.inr (by decide +kernel)

def cell2355 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 14, 20], ![12, 180, 348, 348, 492], 13089970/10^8, 114575951/10^8⟩
theorem cell2355_ok : cell2355.linearCheck = true ∨ cell2355.check = true :=
  Or.inl (by decide +kernel)

def cell2356 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 14, 21], ![12, 180, 348, 348, 516], 13089970/10^8, 112280314/10^8⟩
theorem cell2356_ok : cell2356.linearCheck = true ∨ cell2356.check = true :=
  Or.inl (by decide +kernel)

def cell2357 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 14, 22], ![12, 180, 348, 348, 540], 13089970/10^8, 109210345/10^8⟩
theorem cell2357_ok : cell2357.linearCheck = true ∨ cell2357.check = true :=
  Or.inl (by decide +kernel)

def cell2358 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 14, 23], ![12, 180, 348, 348, 564], 13089970/10^8, 105518144/10^8⟩
theorem cell2358_ok : cell2358.linearCheck = true ∨ cell2358.check = true :=
  Or.inl (by decide +kernel)

def cell2359 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 15, 20], ![12, 180, 348, 372, 492], 13089970/10^8, 140246702/10^8⟩
theorem cell2359_ok : cell2359.linearCheck = true ∨ cell2359.check = true :=
  Or.inl (by decide +kernel)

def cell2360 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 15, 21], ![12, 180, 348, 372, 516], 13089970/10^8, 138377592/10^8⟩
theorem cell2360_ok : cell2360.linearCheck = true ∨ cell2360.check = true :=
  Or.inl (by decide +kernel)

def cell2361 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 15, 22], ![12, 180, 348, 372, 540], 13089970/10^8, 134594304/10^8⟩
theorem cell2361_ok : cell2361.linearCheck = true ∨ cell2361.check = true :=
  Or.inl (by decide +kernel)

def cell2362 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 15, 23], ![12, 180, 348, 372, 564], 13089970/10^8, 129001250/10^8⟩
theorem cell2362_ok : cell2362.linearCheck = true ∨ cell2362.check = true :=
  Or.inl (by decide +kernel)

def cell2363 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 16, 18], ![12, 180, 348, 396, 444], 13089970/10^8, 157391586/10^8⟩
theorem cell2363_ok : cell2363.linearCheck = true ∨ cell2363.check = true :=
  Or.inl (by decide +kernel)

def cell2364 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 16, 19], ![12, 180, 348, 396, 468], 13089970/10^8, 162197910/10^8⟩
theorem cell2364_ok : cell2364.linearCheck = true ∨ cell2364.check = true :=
  Or.inl (by decide +kernel)

def cell2365 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 16, 20], ![12, 180, 348, 396, 492], 13089970/10^8, 164366384/10^8⟩
theorem cell2365_ok : cell2365.linearCheck = true ∨ cell2365.check = true :=
  Or.inl (by decide +kernel)

def cell2366 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 16, 21], ![12, 180, 348, 396, 516], 13089970/10^8, 163854479/10^8⟩
theorem cell2366_ok : cell2366.linearCheck = true ∨ cell2366.check = true :=
  Or.inl (by decide +kernel)

def cell2367 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 16, 22], ![12, 180, 348, 396, 540], 13089970/10^8, 160672210/10^8⟩
theorem cell2367_ok : cell2367.linearCheck = true ∨ cell2367.check = true :=
  Or.inl (by decide +kernel)

def cell2368 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 17, 18], ![12, 180, 348, 420, 444], 13089970/10^8, 174011893/10^8⟩
theorem cell2368_ok : cell2368.linearCheck = true ∨ cell2368.check = true :=
  Or.inl (by decide +kernel)

def cell2369 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 17, 19], ![12, 180, 348, 420, 468], 13089970/10^8, 181649535/10^8⟩
theorem cell2369_ok : cell2369.linearCheck = true ∨ cell2369.check = true :=
  Or.inr (by decide +kernel)

def cell2370 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 17, 20], ![12, 180, 348, 420, 492], 13089970/10^8, 186194691/10^8⟩
theorem cell2370_ok : cell2370.linearCheck = true ∨ cell2370.check = true :=
  Or.inr (by decide +kernel)

def cell2371 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 17, 21], ![12, 180, 348, 420, 516], 13089970/10^8, 187568464/10^8⟩
theorem cell2371_ok : cell2371.linearCheck = true ∨ cell2371.check = true :=
  Or.inr (by decide +kernel)

def cell2372 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 17, 22], ![12, 180, 348, 420, 540], 13089970/10^8, 185747029/10^8⟩
theorem cell2372_ok : cell2372.linearCheck = true ∨ cell2372.check = true :=
  Or.inr (by decide +kernel)

def cell2373 : QuadraticCell :=
  ⟨24, ![0, 7, 14, 18, 18], ![12, 180, 348, 444, 444], 13089970/10^8, 187667010/10^8⟩
theorem cell2373_ok : cell2373.linearCheck = true ∨ cell2373.check = true :=
  Or.inr (by decide +kernel)

def cell2374 : QuadraticCell :=
  ⟨24, ![0, 7, 15, 15, 20], ![12, 180, 372, 372, 492], 13089970/10^8, 166052984/10^8⟩
theorem cell2374_ok : cell2374.linearCheck = true ∨ cell2374.check = true :=
  Or.inl (by decide +kernel)

def cell2375 : QuadraticCell :=
  ⟨24, ![0, 7, 15, 15, 21], ![12, 180, 372, 372, 516], 13089970/10^8, 164477396/10^8⟩
theorem cell2375_ok : cell2375.linearCheck = true ∨ cell2375.check = true :=
  Or.inl (by decide +kernel)

def cell2376 : QuadraticCell :=
  ⟨24, ![0, 7, 15, 15, 22], ![12, 180, 372, 372, 540], 13089970/10^8, 160210239/10^8⟩
theorem cell2376_ok : cell2376.linearCheck = true ∨ cell2376.check = true :=
  Or.inl (by decide +kernel)

def cell2377 : QuadraticCell :=
  ⟨24, ![0, 7, 15, 15, 23], ![12, 180, 372, 372, 564], 13089970/10^8, 153334709/10^8⟩
theorem cell2377_ok : cell2377.linearCheck = true ∨ cell2377.check = true :=
  Or.inl (by decide +kernel)

def cell2378 : QuadraticCell :=
  ⟨24, ![0, 7, 15, 16, 18], ![12, 180, 372, 396, 444], 13089970/10^8, 181545716/10^8⟩
theorem cell2378_ok : cell2378.linearCheck = true ∨ cell2378.check = true :=
  Or.inr (by decide +kernel)

def cell2379 : QuadraticCell :=
  ⟨24, ![0, 7, 15, 16, 19], ![12, 180, 372, 396, 468], 13089970/10^8, 187553675/10^8⟩
theorem cell2379_ok : cell2379.linearCheck = true ∨ cell2379.check = true :=
  Or.inr (by decide +kernel)

def cell2380 : QuadraticCell :=
  ⟨24, ![0, 7, 15, 16, 20], ![12, 180, 372, 396, 492], 13089970/10^8, 190360944/10^8⟩
theorem cell2380_ok : cell2380.linearCheck = true ∨ cell2380.check = true :=
  Or.inr (by decide +kernel)

def cell2381 : QuadraticCell :=
  ⟨24, ![0, 7, 15, 16, 21], ![12, 180, 372, 396, 516], 13089970/10^8, 189919118/10^8⟩
theorem cell2381_ok : cell2381.linearCheck = true ∨ cell2381.check = true :=
  Or.inr (by decide +kernel)

def cell2382 : QuadraticCell :=
  ⟨24, ![0, 7, 15, 16, 22], ![12, 180, 372, 396, 540], 13089970/10^8, 186235813/10^8⟩
theorem cell2382_ok : cell2382.linearCheck = true ∨ cell2382.check = true :=
  Or.inr (by decide +kernel)

def cell2383 : QuadraticCell :=
  ⟨24, ![0, 7, 17, 19, 21], ![12, 180, 420, 468, 516], 13089970/10^8, 303399399/10^8⟩
theorem cell2383_ok : cell2383.linearCheck = true ∨ cell2383.check = true :=
  Or.inr (by decide +kernel)

def cell2384 : QuadraticCell :=
  ⟨24, ![0, 7, 17, 19, 22], ![12, 180, 420, 468, 540], 13089970/10^8, 304986020/10^8⟩
theorem cell2384_ok : cell2384.linearCheck = true ∨ cell2384.check = true :=
  Or.inr (by decide +kernel)

def cell2385 : QuadraticCell :=
  ⟨24, ![0, 7, 18, 18, 22], ![12, 180, 444, 444, 540], 13089970/10^8, 308607883/10^8⟩
theorem cell2385_ok : cell2385.linearCheck = true ∨ cell2385.check = true :=
  Or.inr (by decide +kernel)

def cell2386 : QuadraticCell :=
  ⟨24, ![0, 7, 18, 19, 22], ![12, 180, 444, 468, 540], 13089970/10^8, 328994711/10^8⟩
theorem cell2386_ok : cell2386.linearCheck = true ∨ cell2386.check = true :=
  Or.inl (by decide +kernel)

def cell2387 : QuadraticCell :=
  ⟨24, ![0, 7, 19, 19, 22], ![12, 180, 468, 468, 540], 13089970/10^8, 350141658/10^8⟩
theorem cell2387_ok : cell2387.linearCheck = true ∨ cell2387.check = true :=
  Or.inl (by decide +kernel)

def cell2388 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 8, 8], ![12, 204, 204, 204, 204], 13089970/10^8, 333358640/10^8⟩
theorem cell2388_ok : cell2388.linearCheck = true ∨ cell2388.check = true :=
  Or.inl (by decide +kernel)

def cell2389 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 8, 9], ![12, 204, 204, 204, 228], 13089970/10^8, 318197358/10^8⟩
theorem cell2389_ok : cell2389.linearCheck = true ∨ cell2389.check = true :=
  Or.inl (by decide +kernel)

def cell2390 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 8, 15], ![12, 204, 204, 204, 372], 13089970/10^8, 177360381/10^8⟩
theorem cell2390_ok : cell2390.linearCheck = true ∨ cell2390.check = true :=
  Or.inl (by decide +kernel)

def cell2391 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 8, 16], ![12, 204, 204, 204, 396], 13089970/10^8, 160154747/10^8⟩
theorem cell2391_ok : cell2391.linearCheck = true ∨ cell2391.check = true :=
  Or.inl (by decide +kernel)

def cell2392 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 8, 17], ![12, 204, 204, 204, 420], 13089970/10^8, 151953611/10^8⟩
theorem cell2392_ok : cell2392.linearCheck = true ∨ cell2392.check = true :=
  Or.inl (by decide +kernel)

def cell2393 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 9, 9], ![12, 204, 204, 228, 228], 13089970/10^8, 304522744/10^8⟩
theorem cell2393_ok : cell2393.linearCheck = true ∨ cell2393.check = true :=
  Or.inr (by decide +kernel)

def cell2394 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 9, 14], ![12, 204, 204, 228, 348], 13089970/10^8, 189987044/10^8⟩
theorem cell2394_ok : cell2394.linearCheck = true ∨ cell2394.check = true :=
  Or.inr (by decide +kernel)

def cell2395 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 9, 15], ![12, 204, 204, 228, 372], 13089970/10^8, 165638597/10^8⟩
theorem cell2395_ok : cell2395.linearCheck = true ∨ cell2395.check = true :=
  Or.inl (by decide +kernel)

def cell2396 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 9, 16], ![12, 204, 204, 228, 396], 13089970/10^8, 145863708/10^8⟩
theorem cell2396_ok : cell2396.linearCheck = true ∨ cell2396.check = true :=
  Or.inl (by decide +kernel)

def cell2397 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 9, 17], ![12, 204, 204, 228, 420], 13089970/10^8, 134294806/10^8⟩
theorem cell2397_ok : cell2397.linearCheck = true ∨ cell2397.check = true :=
  Or.inl (by decide +kernel)

def cell2398 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 10, 14], ![12, 204, 204, 252, 348], 13089970/10^8, 176447677/10^8⟩
theorem cell2398_ok : cell2398.linearCheck = true ∨ cell2398.check = true :=
  Or.inl (by decide +kernel)

def cell2399 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 10, 15], ![12, 204, 204, 252, 372], 13089970/10^8, 151088095/10^8⟩
theorem cell2399_ok : cell2399.linearCheck = true ∨ cell2399.check = true :=
  Or.inl (by decide +kernel)

def cell2400 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 11, 13], ![12, 204, 204, 276, 324], 13089970/10^8, 185721459/10^8⟩
theorem cell2400_ok : cell2400.linearCheck = true ∨ cell2400.check = true :=
  Or.inr (by decide +kernel)

def cell2401 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 11, 14], ![12, 204, 204, 276, 348], 13089970/10^8, 159905780/10^8⟩
theorem cell2401_ok : cell2401.linearCheck = true ∨ cell2401.check = true :=
  Or.inl (by decide +kernel)

def cell2402 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 11, 15], ![12, 204, 204, 276, 372], 13089970/10^8, 133959590/10^8⟩
theorem cell2402_ok : cell2402.linearCheck = true ∨ cell2402.check = true :=
  Or.inl (by decide +kernel)

def cell2403 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 12, 12], ![12, 204, 204, 300, 300], 13089970/10^8, 189263430/10^8⟩
theorem cell2403_ok : cell2403.linearCheck = true ∨ cell2403.check = true :=
  Or.inr (by decide +kernel)

def cell2404 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 12, 13], ![12, 204, 204, 300, 324], 13089970/10^8, 165905739/10^8⟩
theorem cell2404_ok : cell2404.linearCheck = true ∨ cell2404.check = true :=
  Or.inl (by decide +kernel)

def cell2405 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 13, 13], ![12, 204, 204, 324, 324], 13089970/10^8, 143498256/10^8⟩
theorem cell2405_ok : cell2405.linearCheck = true ∨ cell2405.check = true :=
  Or.inl (by decide +kernel)

def cell2406 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 16, 22], ![12, 204, 204, 396, 540], 13089970/10^8, 137774650/10^8⟩
theorem cell2406_ok : cell2406.linearCheck = true ∨ cell2406.check = true :=
  Or.inl (by decide +kernel)

def cell2407 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 17, 22], ![12, 204, 204, 420, 540], 13089970/10^8, 160439171/10^8⟩
theorem cell2407_ok : cell2407.linearCheck = true ∨ cell2407.check = true :=
  Or.inl (by decide +kernel)

def cell2408 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 18, 20], ![12, 204, 204, 444, 492], 13089970/10^8, 151471728/10^8⟩
theorem cell2408_ok : cell2408.linearCheck = true ∨ cell2408.check = true :=
  Or.inl (by decide +kernel)

def cell2409 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 18, 21], ![12, 204, 204, 444, 516], 13089970/10^8, 170182998/10^8⟩
theorem cell2409_ok : cell2409.linearCheck = true ∨ cell2409.check = true :=
  Or.inl (by decide +kernel)

def cell2410 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 18, 22], ![12, 204, 204, 444, 540], 13089970/10^8, 186024273/10^8⟩
theorem cell2410_ok : cell2410.linearCheck = true ∨ cell2410.check = true :=
  Or.inr (by decide +kernel)

def cell2411 : QuadraticCell :=
  ⟨24, ![0, 8, 8, 19, 20], ![12, 204, 204, 468, 492], 13089970/10^8, 176536687/10^8⟩
theorem cell2411_ok : cell2411.linearCheck = true ∨ cell2411.check = true :=
  Or.inl (by decide +kernel)

def cell2412 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 9, 14], ![12, 204, 228, 228, 348], 13089970/10^8, 182859192/10^8⟩
theorem cell2412_ok : cell2412.linearCheck = true ∨ cell2412.check = true :=
  Or.inr (by decide +kernel)

def cell2413 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 9, 15], ![12, 204, 228, 228, 372], 13089970/10^8, 157412045/10^8⟩
theorem cell2413_ok : cell2413.linearCheck = true ∨ cell2413.check = true :=
  Or.inl (by decide +kernel)

def cell2414 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 9, 16], ![12, 204, 228, 228, 396], 13089970/10^8, 135151273/10^8⟩
theorem cell2414_ok : cell2414.linearCheck = true ∨ cell2414.check = true :=
  Or.inl (by decide +kernel)

def cell2415 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 9, 17], ![12, 204, 228, 228, 420], 13089970/10^8, 119763336/10^8⟩
theorem cell2415_ok : cell2415.linearCheck = true ∨ cell2415.check = true :=
  Or.inl (by decide +kernel)

def cell2416 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 10, 13], ![12, 204, 228, 252, 324], 13089970/10^8, 198308643/10^8⟩
theorem cell2416_ok : cell2416.linearCheck = true ∨ cell2416.check = true :=
  Or.inr (by decide +kernel)

def cell2417 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 10, 14], ![12, 204, 228, 252, 348], 13089970/10^8, 172605662/10^8⟩
theorem cell2417_ok : cell2417.linearCheck = true ∨ cell2417.check = true :=
  Or.inl (by decide +kernel)

def cell2418 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 10, 15], ![12, 204, 228, 252, 372], 13089970/10^8, 146582893/10^8⟩
theorem cell2418_ok : cell2418.linearCheck = true ∨ cell2418.check = true :=
  Or.inl (by decide +kernel)

def cell2419 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 11, 13], ![12, 204, 228, 276, 324], 13089970/10^8, 184333921/10^8⟩
theorem cell2419_ok : cell2419.linearCheck = true ∨ cell2419.check = true :=
  Or.inr (by decide +kernel)

def cell2420 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 11, 14], ![12, 204, 228, 276, 348], 13089970/10^8, 159402492/10^8⟩
theorem cell2420_ok : cell2420.linearCheck = true ∨ cell2420.check = true :=
  Or.inl (by decide +kernel)

def cell2421 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 11, 15], ![12, 204, 228, 276, 372], 13089970/10^8, 133358418/10^8⟩
theorem cell2421_ok : cell2421.linearCheck = true ∨ cell2421.check = true :=
  Or.inl (by decide +kernel)

def cell2422 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 12, 12], ![12, 204, 228, 300, 300], 13089970/10^8, 188651689/10^8⟩
theorem cell2422_ok : cell2422.linearCheck = true ∨ cell2422.check = true :=
  Or.inr (by decide +kernel)

def cell2423 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 12, 13], ![12, 204, 228, 300, 324], 13089970/10^8, 167257321/10^8⟩
theorem cell2423_ok : cell2423.linearCheck = true ∨ cell2423.check = true :=
  Or.inl (by decide +kernel)

def cell2424 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 13, 13], ![12, 204, 228, 324, 324], 13089970/10^8, 147389044/10^8⟩
theorem cell2424_ok : cell2424.linearCheck = true ∨ cell2424.check = true :=
  Or.inl (by decide +kernel)

def cell2425 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 16, 22], ![12, 204, 228, 396, 540], 13089970/10^8, 115290968/10^8⟩
theorem cell2425_ok : cell2425.linearCheck = true ∨ cell2425.check = true :=
  Or.inl (by decide +kernel)

def cell2426 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 17, 22], ![12, 204, 228, 420, 540], 13089970/10^8, 139173983/10^8⟩
theorem cell2426_ok : cell2426.linearCheck = true ∨ cell2426.check = true :=
  Or.inl (by decide +kernel)

def cell2427 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 18, 20], ![12, 204, 228, 444, 492], 13089970/10^8, 135233439/10^8⟩
theorem cell2427_ok : cell2427.linearCheck = true ∨ cell2427.check = true :=
  Or.inl (by decide +kernel)

def cell2428 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 18, 21], ![12, 204, 228, 444, 516], 13089970/10^8, 151471728/10^8⟩
theorem cell2428_ok : cell2428.linearCheck = true ∨ cell2428.check = true :=
  Or.inl (by decide +kernel)

def cell2429 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 18, 22], ![12, 204, 228, 444, 540], 13089970/10^8, 165136116/10^8⟩
theorem cell2429_ok : cell2429.linearCheck = true ∨ cell2429.check = true :=
  Or.inl (by decide +kernel)

def cell2430 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 19, 20], ![12, 204, 228, 468, 492], 13089970/10^8, 159151614/10^8⟩
theorem cell2430_ok : cell2430.linearCheck = true ∨ cell2430.check = true :=
  Or.inl (by decide +kernel)

def cell2431 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 19, 21], ![12, 204, 228, 468, 516], 13089970/10^8, 176536687/10^8⟩
theorem cell2431_ok : cell2431.linearCheck = true ∨ cell2431.check = true :=
  Or.inl (by decide +kernel)

def cell2432 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 19, 22], ![12, 204, 228, 468, 540], 13089970/10^8, 190932494/10^8⟩
theorem cell2432_ok : cell2432.linearCheck = true ∨ cell2432.check = true :=
  Or.inr (by decide +kernel)

def cell2433 : QuadraticCell :=
  ⟨24, ![0, 8, 9, 20, 20], ![12, 204, 228, 492, 492], 13089970/10^8, 180766167/10^8⟩
theorem cell2433_ok : cell2433.linearCheck = true ∨ cell2433.check = true :=
  Or.inr (by decide +kernel)

def cell2434 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 10, 13], ![12, 204, 252, 252, 324], 13089970/10^8, 190690934/10^8⟩
theorem cell2434_ok : cell2434.linearCheck = true ∨ cell2434.check = true :=
  Or.inr (by decide +kernel)

def cell2435 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 10, 14], ![12, 204, 252, 252, 348], 13089970/10^8, 165864138/10^8⟩
theorem cell2435_ok : cell2435.linearCheck = true ∨ cell2435.check = true :=
  Or.inl (by decide +kernel)

def cell2436 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 10, 15], ![12, 204, 252, 252, 372], 13089970/10^8, 139848146/10^8⟩
theorem cell2436_ok : cell2436.linearCheck = true ∨ cell2436.check = true :=
  Or.inl (by decide +kernel)

def cell2437 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 11, 12], ![12, 204, 252, 276, 300], 13089970/10^8, 200747214/10^8⟩
theorem cell2437_ok : cell2437.linearCheck = true ∨ cell2437.check = true :=
  Or.inr (by decide +kernel)

def cell2438 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 11, 13], ![12, 204, 252, 276, 324], 13089970/10^8, 179811662/10^8⟩
theorem cell2438_ok : cell2438.linearCheck = true ∨ cell2438.check = true :=
  Or.inr (by decide +kernel)

def cell2439 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 11, 14], ![12, 204, 252, 276, 348], 13089970/10^8, 156345378/10^8⟩
theorem cell2439_ok : cell2439.linearCheck = true ∨ cell2439.check = true :=
  Or.inl (by decide +kernel)

def cell2440 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 11, 15], ![12, 204, 252, 276, 372], 13089970/10^8, 131041796/10^8⟩
theorem cell2440_ok : cell2440.linearCheck = true ∨ cell2440.check = true :=
  Or.inl (by decide +kernel)

def cell2441 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 12, 12], ![12, 204, 252, 300, 300], 13089970/10^8, 184822347/10^8⟩
theorem cell2441_ok : cell2441.linearCheck = true ∨ cell2441.check = true :=
  Or.inr (by decide +kernel)

def cell2442 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 12, 13], ![12, 204, 252, 300, 324], 13089970/10^8, 165857212/10^8⟩
theorem cell2442_ok : cell2442.linearCheck = true ∨ cell2442.check = true :=
  Or.inl (by decide +kernel)

def cell2443 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 13, 13], ![12, 204, 252, 324, 324], 13089970/10^8, 149066752/10^8⟩
theorem cell2443_ok : cell2443.linearCheck = true ∨ cell2443.check = true :=
  Or.inl (by decide +kernel)

def cell2444 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 18, 22], ![12, 204, 252, 444, 540], 13089970/10^8, 151471728/10^8⟩
theorem cell2444_ok : cell2444.linearCheck = true ∨ cell2444.check = true :=
  Or.inl (by decide +kernel)

def cell2445 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 19, 22], ![12, 204, 252, 468, 540], 13089970/10^8, 176536687/10^8⟩
theorem cell2445_ok : cell2445.linearCheck = true ∨ cell2445.check = true :=
  Or.inl (by decide +kernel)

def cell2446 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 20, 20], ![12, 204, 252, 492, 492], 13089970/10^8, 169957404/10^8⟩
theorem cell2446_ok : cell2446.linearCheck = true ∨ cell2446.check = true :=
  Or.inl (by decide +kernel)

def cell2447 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 20, 21], ![12, 204, 252, 492, 516], 13089970/10^8, 186337019/10^8⟩
theorem cell2447_ok : cell2447.linearCheck = true ∨ cell2447.check = true :=
  Or.inr (by decide +kernel)

def cell2448 : QuadraticCell :=
  ⟨24, ![0, 8, 10, 20, 22], ![12, 204, 252, 492, 540], 13089970/10^8, 199571785/10^8⟩
theorem cell2448_ok : cell2448.linearCheck = true ∨ cell2448.check = true :=
  Or.inr (by decide +kernel)

def cell2449 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 11, 12], ![12, 204, 276, 276, 300], 13089970/10^8, 190922100/10^8⟩
theorem cell2449_ok : cell2449.linearCheck = true ∨ cell2449.check = true :=
  Or.inr (by decide +kernel)

def cell2450 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 11, 13], ![12, 204, 276, 276, 324], 13089970/10^8, 172233569/10^8⟩
theorem cell2450_ok : cell2450.linearCheck = true ∨ cell2450.check = true :=
  Or.inl (by decide +kernel)

def cell2451 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 11, 14], ![12, 204, 276, 276, 348], 13089970/10^8, 150797244/10^8⟩
theorem cell2451_ok : cell2451.linearCheck = true ∨ cell2451.check = true :=
  Or.inl (by decide +kernel)

def cell2452 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 11, 15], ![12, 204, 276, 276, 372], 13089970/10^8, 127080161/10^8⟩
theorem cell2452_ok : cell2452.linearCheck = true ∨ cell2452.check = true :=
  Or.inl (by decide +kernel)

def cell2453 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 12, 12], ![12, 204, 276, 300, 300], 13089970/10^8, 177841585/10^8⟩
theorem cell2453_ok : cell2453.linearCheck = true ∨ cell2453.check = true :=
  Or.inl (by decide +kernel)

def cell2454 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 12, 13], ![12, 204, 276, 300, 324], 13089970/10^8, 161732211/10^8⟩
theorem cell2454_ok : cell2454.linearCheck = true ∨ cell2454.check = true :=
  Or.inl (by decide +kernel)

def cell2455 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 13, 13], ![12, 204, 276, 324, 324], 13089970/10^8, 148492270/10^8⟩
theorem cell2455_ok : cell2455.linearCheck = true ∨ cell2455.check = true :=
  Or.inl (by decide +kernel)

def cell2456 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 18, 22], ![12, 204, 276, 444, 540], 13089970/10^8, 148057757/10^8⟩
theorem cell2456_ok : cell2456.linearCheck = true ∨ cell2456.check = true :=
  Or.inl (by decide +kernel)

def cell2457 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 19, 22], ![12, 204, 276, 468, 540], 13089970/10^8, 171642458/10^8⟩
theorem cell2457_ok : cell2457.linearCheck = true ∨ cell2457.check = true :=
  Or.inl (by decide +kernel)

def cell2458 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 20, 20], ![12, 204, 276, 492, 492], 13089970/10^8, 169453760/10^8⟩
theorem cell2458_ok : cell2458.linearCheck = true ∨ cell2458.check = true :=
  Or.inl (by decide +kernel)

def cell2459 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 20, 21], ![12, 204, 276, 492, 516], 13089970/10^8, 182675061/10^8⟩
theorem cell2459_ok : cell2459.linearCheck = true ∨ cell2459.check = true :=
  Or.inr (by decide +kernel)

def cell2460 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 20, 22], ![12, 204, 276, 492, 540], 13089970/10^8, 192772057/10^8⟩
theorem cell2460_ok : cell2460.linearCheck = true ∨ cell2460.check = true :=
  Or.inr (by decide +kernel)

def cell2461 : QuadraticCell :=
  ⟨24, ![0, 8, 11, 21, 21], ![12, 204, 276, 516, 516], 13089970/10^8, 198465983/10^8⟩
theorem cell2461_ok : cell2461.linearCheck = true ∨ cell2461.check = true :=
  Or.inr (by decide +kernel)

def cell2462 : QuadraticCell :=
  ⟨24, ![0, 8, 12, 12, 12], ![12, 204, 300, 300, 300], 13089970/10^8, 167830203/10^8⟩
theorem cell2462_ok : cell2462.linearCheck = true ∨ cell2462.check = true :=
  Or.inl (by decide +kernel)

def cell2463 : QuadraticCell :=
  ⟨24, ![0, 8, 12, 12, 13], ![12, 204, 300, 300, 324], 13089970/10^8, 154961870/10^8⟩
theorem cell2463_ok : cell2463.linearCheck = true ∨ cell2463.check = true :=
  Or.inl (by decide +kernel)

def cell2464 : QuadraticCell :=
  ⟨24, ![0, 8, 12, 13, 13], ![12, 204, 300, 324, 324], 13089970/10^8, 145678934/10^8⟩
theorem cell2464_ok : cell2464.linearCheck = true ∨ cell2464.check = true :=
  Or.inl (by decide +kernel)

def cell2465 : QuadraticCell :=
  ⟨24, ![0, 8, 12, 18, 20], ![12, 204, 300, 444, 492], 13089970/10^8, 150367962/10^8⟩
theorem cell2465_ok : cell2465.linearCheck = true ∨ cell2465.check = true :=
  Or.inl (by decide +kernel)

def cell2466 : QuadraticCell :=
  ⟨24, ![0, 8, 12, 18, 21], ![12, 204, 300, 444, 516], 13089970/10^8, 154290224/10^8⟩
theorem cell2466_ok : cell2466.linearCheck = true ∨ cell2466.check = true :=
  Or.inl (by decide +kernel)

def cell2467 : QuadraticCell :=
  ⟨24, ![0, 8, 12, 19, 20], ![12, 204, 300, 468, 492], 13089970/10^8, 166293923/10^8⟩
theorem cell2467_ok : cell2467.linearCheck = true ∨ cell2467.check = true :=
  Or.inl (by decide +kernel)

def cell2468 : QuadraticCell :=
  ⟨24, ![0, 8, 12, 19, 21], ![12, 204, 300, 468, 516], 13089970/10^8, 173288724/10^8⟩
theorem cell2468_ok : cell2468.linearCheck = true ∨ cell2468.check = true :=
  Or.inl (by decide +kernel)

def cell2469 : QuadraticCell :=
  ⟨24, ![0, 8, 12, 20, 20], ![12, 204, 300, 492, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell2469_ok : cell2469.linearCheck = true ∨ cell2469.check = true :=
  Or.inl (by decide +kernel)

def cell2470 : QuadraticCell :=
  ⟨24, ![0, 8, 12, 20, 21], ![12, 204, 300, 492, 516], 13089970/10^8, 189386026/10^8⟩
theorem cell2470_ok : cell2470.linearCheck = true ∨ cell2470.check = true :=
  Or.inr (by decide +kernel)

def cell2471 : QuadraticCell :=
  ⟨24, ![0, 8, 12, 20, 22], ![12, 204, 300, 492, 540], 13089970/10^8, 196157056/10^8⟩
theorem cell2471_ok : cell2471.linearCheck = true ∨ cell2471.check = true :=
  Or.inr (by decide +kernel)

def cell2472 : QuadraticCell :=
  ⟨24, ![0, 8, 12, 21, 21], ![12, 204, 300, 516, 516], 13089970/10^8, 202291552/10^8⟩
theorem cell2472_ok : cell2472.linearCheck = true ∨ cell2472.check = true :=
  Or.inr (by decide +kernel)

def cell2473 : QuadraticCell :=
  ⟨24, ![0, 8, 13, 13, 13], ![12, 204, 324, 324, 324], 13089970/10^8, 140692892/10^8⟩
theorem cell2473_ok : cell2473.linearCheck = true ∨ cell2473.check = true :=
  Or.inl (by decide +kernel)

def cell2474 : QuadraticCell :=
  ⟨24, ![0, 8, 13, 18, 20], ![12, 204, 324, 444, 492], 13089970/10^8, 172683800/10^8⟩
theorem cell2474_ok : cell2474.linearCheck = true ∨ cell2474.check = true :=
  Or.inl (by decide +kernel)

def cell2475 : QuadraticCell :=
  ⟨24, ![0, 8, 13, 18, 21], ![12, 204, 324, 444, 516], 13089970/10^8, 174164177/10^8⟩
theorem cell2475_ok : cell2475.linearCheck = true ∨ cell2475.check = true :=
  Or.inl (by decide +kernel)

def cell2476 : QuadraticCell :=
  ⟨24, ![0, 8, 13, 19, 20], ![12, 204, 324, 468, 492], 13089970/10^8, 186715933/10^8⟩
theorem cell2476_ok : cell2476.linearCheck = true ∨ cell2476.check = true :=
  Or.inr (by decide +kernel)

def cell2477 : QuadraticCell :=
  ⟨24, ![0, 8, 13, 19, 21], ![12, 204, 324, 468, 516], 13089970/10^8, 191197985/10^8⟩
theorem cell2477_ok : cell2477.linearCheck = true ∨ cell2477.check = true :=
  Or.inr (by decide +kernel)

def cell2478 : QuadraticCell :=
  ⟨24, ![0, 8, 13, 20, 20], ![12, 204, 324, 492, 492], 13089970/10^8, 197564263/10^8⟩
theorem cell2478_ok : cell2478.linearCheck = true ∨ cell2478.check = true :=
  Or.inr (by decide +kernel)

def cell2479 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 14, 16], ![12, 204, 348, 348, 396], 13089970/10^8, 135151273/10^8⟩
theorem cell2479_ok : cell2479.linearCheck = true ∨ cell2479.check = true :=
  Or.inl (by decide +kernel)

def cell2480 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 14, 17], ![12, 204, 348, 348, 420], 13089970/10^8, 132792131/10^8⟩
theorem cell2480_ok : cell2480.linearCheck = true ∨ cell2480.check = true :=
  Or.inl (by decide +kernel)

def cell2481 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 14, 18], ![12, 204, 348, 348, 444], 13089970/10^8, 128718821/10^8⟩
theorem cell2481_ok : cell2481.linearCheck = true ∨ cell2481.check = true :=
  Or.inl (by decide +kernel)

def cell2482 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 14, 19], ![12, 204, 348, 348, 468], 13089970/10^8, 123056141/10^8⟩
theorem cell2482_ok : cell2482.linearCheck = true ∨ cell2482.check = true :=
  Or.inl (by decide +kernel)

def cell2483 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 14, 20], ![12, 204, 348, 348, 492], 13089970/10^8, 115990291/10^8⟩
theorem cell2483_ok : cell2483.linearCheck = true ∨ cell2483.check = true :=
  Or.inl (by decide +kernel)

def cell2484 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 14, 21], ![12, 204, 348, 348, 516], 13089970/10^8, 107779605/10^8⟩
theorem cell2484_ok : cell2484.linearCheck = true ∨ cell2484.check = true :=
  Or.inl (by decide +kernel)

def cell2485 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 15, 16], ![12, 204, 348, 372, 396], 13089970/10^8, 145863708/10^8⟩
theorem cell2485_ok : cell2485.linearCheck = true ∨ cell2485.check = true :=
  Or.inl (by decide +kernel)

def cell2486 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 15, 17], ![12, 204, 348, 372, 420], 13089970/10^8, 147731069/10^8⟩
theorem cell2486_ok : cell2486.linearCheck = true ∨ cell2486.check = true :=
  Or.inl (by decide +kernel)

def cell2487 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 15, 18], ![12, 204, 348, 372, 444], 13089970/10^8, 147387302/10^8⟩
theorem cell2487_ok : cell2487.linearCheck = true ∨ cell2487.check = true :=
  Or.inl (by decide +kernel)

def cell2488 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 15, 19], ![12, 204, 348, 372, 468], 13089970/10^8, 144840530/10^8⟩
theorem cell2488_ok : cell2488.linearCheck = true ∨ cell2488.check = true :=
  Or.inl (by decide +kernel)

def cell2489 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 15, 20], ![12, 204, 348, 372, 492], 13089970/10^8, 140151614/10^8⟩
theorem cell2489_ok : cell2489.linearCheck = true ∨ cell2489.check = true :=
  Or.inl (by decide +kernel)

def cell2490 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 15, 21], ![12, 204, 348, 372, 516], 13089970/10^8, 133436016/10^8⟩
theorem cell2490_ok : cell2490.linearCheck = true ∨ cell2490.check = true :=
  Or.inl (by decide +kernel)

def cell2491 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 16, 16], ![12, 204, 348, 396, 396], 13089970/10^8, 154271750/10^8⟩
theorem cell2491_ok : cell2491.linearCheck = true ∨ cell2491.check = true :=
  Or.inl (by decide +kernel)

def cell2492 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 16, 17], ![12, 204, 348, 396, 420], 13089970/10^8, 160201577/10^8⟩
theorem cell2492_ok : cell2492.linearCheck = true ∨ cell2492.check = true :=
  Or.inl (by decide +kernel)

def cell2493 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 16, 18], ![12, 204, 348, 396, 444], 13089970/10^8, 163534269/10^8⟩
theorem cell2493_ok : cell2493.linearCheck = true ∨ cell2493.check = true :=
  Or.inl (by decide +kernel)

def cell2494 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 16, 19], ![12, 204, 348, 396, 468], 13089970/10^8, 164204089/10^8⟩
theorem cell2494_ok : cell2494.linearCheck = true ∨ cell2494.check = true :=
  Or.inl (by decide +kernel)

def cell2495 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 16, 20], ![12, 204, 348, 396, 492], 13089970/10^8, 162197910/10^8⟩
theorem cell2495_ok : cell2495.linearCheck = true ∨ cell2495.check = true :=
  Or.inl (by decide +kernel)

def cell2496 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 16, 21], ![12, 204, 348, 396, 516], 13089970/10^8, 157555131/10^8⟩
theorem cell2496_ok : cell2496.linearCheck = true ∨ cell2496.check = true :=
  Or.inl (by decide +kernel)

def cell2497 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 17, 17], ![12, 204, 348, 420, 420], 13089970/10^8, 169977306/10^8⟩
theorem cell2497_ok : cell2497.linearCheck = true ∨ cell2497.check = true :=
  Or.inl (by decide +kernel)

def cell2498 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 17, 18], ![12, 204, 348, 420, 444], 13089970/10^8, 176883356/10^8⟩
theorem cell2498_ok : cell2498.linearCheck = true ∨ cell2498.check = true :=
  Or.inl (by decide +kernel)

def cell2499 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 17, 19], ![12, 204, 348, 420, 468], 13089970/10^8, 180797155/10^8⟩
theorem cell2499_ok : cell2499.linearCheck = true ∨ cell2499.check = true :=
  Or.inr (by decide +kernel)

def cell2500 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 17, 20], ![12, 204, 348, 420, 492], 13089970/10^8, 181649535/10^8⟩
theorem cell2500_ok : cell2500.linearCheck = true ∨ cell2500.check = true :=
  Or.inr (by decide +kernel)

def cell2501 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 17, 21], ![12, 204, 348, 420, 516], 13089970/10^8, 179425456/10^8⟩
theorem cell2501_ok : cell2501.linearCheck = true ∨ cell2501.check = true :=
  Or.inl (by decide +kernel)

def cell2502 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 18, 18], ![12, 204, 348, 444, 444], 13089970/10^8, 187206104/10^8⟩
theorem cell2502_ok : cell2502.linearCheck = true ∨ cell2502.check = true :=
  Or.inr (by decide +kernel)

def cell2503 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 18, 19], ![12, 204, 348, 444, 468], 13089970/10^8, 194325860/10^8⟩
theorem cell2503_ok : cell2503.linearCheck = true ∨ cell2503.check = true :=
  Or.inr (by decide +kernel)

def cell2504 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 18, 20], ![12, 204, 348, 444, 492], 13089970/10^8, 198120787/10^8⟩
theorem cell2504_ok : cell2504.linearCheck = true ∨ cell2504.check = true :=
  Or.inr (by decide +kernel)

def cell2505 : QuadraticCell :=
  ⟨24, ![0, 8, 14, 18, 21], ![12, 204, 348, 444, 516], 13089970/10^8, 198525944/10^8⟩
theorem cell2505_ok : cell2505.linearCheck = true ∨ cell2505.check = true :=
  Or.inr (by decide +kernel)

def cell2506 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 15, 16], ![12, 204, 372, 372, 396], 13089970/10^8, 160154747/10^8⟩
theorem cell2506_ok : cell2506.linearCheck = true ∨ cell2506.check = true :=
  Or.inl (by decide +kernel)

def cell2507 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 15, 17], ![12, 204, 372, 372, 420], 13089970/10^8, 165463453/10^8⟩
theorem cell2507_ok : cell2507.linearCheck = true ∨ cell2507.check = true :=
  Or.inl (by decide +kernel)

def cell2508 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 15, 18], ![12, 204, 372, 372, 444], 13089970/10^8, 168048998/10^8⟩
theorem cell2508_ok : cell2508.linearCheck = true ∨ cell2508.check = true :=
  Or.inl (by decide +kernel)

def cell2509 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 15, 19], ![12, 204, 372, 372, 468], 13089970/10^8, 167862180/10^8⟩
theorem cell2509_ok : cell2509.linearCheck = true ∨ cell2509.check = true :=
  Or.inl (by decide +kernel)

def cell2510 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 15, 20], ![12, 204, 372, 372, 492], 13089970/10^8, 164906546/10^8⟩
theorem cell2510_ok : cell2510.linearCheck = true ∨ cell2510.check = true :=
  Or.inl (by decide +kernel)

def cell2511 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 15, 21], ![12, 204, 372, 372, 516], 13089970/10^8, 159238389/10^8⟩
theorem cell2511_ok : cell2511.linearCheck = true ∨ cell2511.check = true :=
  Or.inl (by decide +kernel)

def cell2512 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 16, 16], ![12, 204, 372, 396, 396], 13089970/10^8, 171725419/10^8⟩
theorem cell2512_ok : cell2512.linearCheck = true ∨ cell2512.check = true :=
  Or.inl (by decide +kernel)

def cell2513 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 16, 17], ![12, 204, 372, 396, 420], 13089970/10^8, 180373933/10^8⟩
theorem cell2513_ok : cell2513.linearCheck = true ∨ cell2513.check = true :=
  Or.inr (by decide +kernel)

def cell2514 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 16, 18], ![12, 204, 372, 396, 444], 13089970/10^8, 185950077/10^8⟩
theorem cell2514_ok : cell2514.linearCheck = true ∨ cell2514.check = true :=
  Or.inr (by decide +kernel)

def cell2515 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 16, 19], ![12, 204, 372, 396, 468], 13089970/10^8, 188357214/10^8⟩
theorem cell2515_ok : cell2515.linearCheck = true ∨ cell2515.check = true :=
  Or.inr (by decide +kernel)

def cell2516 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 16, 20], ![12, 204, 372, 396, 492], 13089970/10^8, 187553675/10^8⟩
theorem cell2516_ok : cell2516.linearCheck = true ∨ cell2516.check = true :=
  Or.inr (by decide +kernel)

def cell2517 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 16, 21], ![12, 204, 372, 396, 516], 13089970/10^8, 183553367/10^8⟩
theorem cell2517_ok : cell2517.linearCheck = true ∨ cell2517.check = true :=
  Or.inr (by decide +kernel)

def cell2518 : QuadraticCell :=
  ⟨24, ![0, 8, 15, 17, 17], ![12, 204, 372, 420, 420], 13089970/10^8, 192205253/10^8⟩
theorem cell2518_ok : cell2518.linearCheck = true ∨ cell2518.check = true :=
  Or.inr (by decide +kernel)

def cell2519 : QuadraticCell :=
  ⟨24, ![0, 8, 16, 16, 16], ![12, 204, 396, 396, 396], 13089970/10^8, 186259665/10^8⟩
theorem cell2519_ok : cell2519.linearCheck = true ∨ cell2519.check = true :=
  Or.inr (by decide +kernel)

def cell2520 : QuadraticCell :=
  ⟨24, ![0, 8, 20, 20, 20], ![12, 204, 492, 492, 492], 13089970/10^8, 352390912/10^8⟩
theorem cell2520_ok : cell2520.linearCheck = true ∨ cell2520.check = true :=
  Or.inl (by decide +kernel)

def cell2521 : QuadraticCell :=
  ⟨24, ![0, 8, 20, 20, 21], ![12, 204, 492, 492, 516], 13089970/10^8, 362397358/10^8⟩
theorem cell2521_ok : cell2521.linearCheck = true ∨ cell2521.check = true :=
  Or.inl (by decide +kernel)

def cell2522 : QuadraticCell :=
  ⟨24, ![0, 8, 20, 21, 21], ![12, 204, 492, 516, 516], 13089970/10^8, 373961632/10^8⟩
theorem cell2522_ok : cell2522.linearCheck = true ∨ cell2522.check = true :=
  Or.inl (by decide +kernel)

def cell2523 : QuadraticCell :=
  ⟨24, ![0, 8, 21, 21, 21], ![12, 204, 516, 516, 516], 13089970/10^8, 386944087/10^8⟩
theorem cell2523_ok : cell2523.linearCheck = true ∨ cell2523.check = true :=
  Or.inl (by decide +kernel)

def cell2524 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 9, 14], ![12, 228, 228, 228, 348], 13089970/10^8, 179284294/10^8⟩
theorem cell2524_ok : cell2524.linearCheck = true ∨ cell2524.check = true :=
  Or.inl (by decide +kernel)

def cell2525 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 9, 15], ![12, 228, 228, 228, 372], 13089970/10^8, 153244660/10^8⟩
theorem cell2525_ok : cell2525.linearCheck = true ∨ cell2525.check = true :=
  Or.inl (by decide +kernel)

def cell2526 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 9, 16], ![12, 228, 228, 228, 396], 13089970/10^8, 128912679/10^8⟩
theorem cell2526_ok : cell2526.linearCheck = true ∨ cell2526.check = true :=
  Or.inl (by decide +kernel)

def cell2527 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 9, 17], ![12, 228, 228, 228, 420], 13089970/10^8, 109610152/10^8⟩
theorem cell2527_ok : cell2527.linearCheck = true ∨ cell2527.check = true :=
  Or.inl (by decide +kernel)

def cell2528 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 10, 13], ![12, 228, 228, 252, 324], 13089970/10^8, 197472670/10^8⟩
theorem cell2528_ok : cell2528.linearCheck = true ∨ cell2528.check = true :=
  Or.inr (by decide +kernel)

def cell2529 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 10, 14], ![12, 228, 228, 252, 348], 13089970/10^8, 172669087/10^8⟩
theorem cell2529_ok : cell2529.linearCheck = true ∨ cell2529.check = true :=
  Or.inl (by decide +kernel)

def cell2530 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 10, 15], ![12, 228, 228, 252, 372], 13089970/10^8, 146657572/10^8⟩
theorem cell2530_ok : cell2530.linearCheck = true ∨ cell2530.check = true :=
  Or.inl (by decide +kernel)

def cell2531 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 11, 13], ![12, 228, 228, 276, 324], 13089970/10^8, 186623942/10^8⟩
theorem cell2531_ok : cell2531.linearCheck = true ∨ cell2531.check = true :=
  Or.inr (by decide +kernel)

def cell2532 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 11, 14], ![12, 228, 228, 276, 348], 13089970/10^8, 163130063/10^8⟩
theorem cell2532_ok : cell2532.linearCheck = true ∨ cell2532.check = true :=
  Or.inl (by decide +kernel)

def cell2533 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 11, 15], ![12, 228, 228, 276, 372], 13089970/10^8, 137792346/10^8⟩
theorem cell2533_ok : cell2533.linearCheck = true ∨ cell2533.check = true :=
  Or.inl (by decide +kernel)

def cell2534 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 12, 12], ![12, 228, 228, 300, 300], 13089970/10^8, 191627870/10^8⟩
theorem cell2534_ok : cell2534.linearCheck = true ∨ cell2534.check = true :=
  Or.inr (by decide +kernel)

def cell2535 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 12, 13], ![12, 228, 228, 300, 324], 13089970/10^8, 172592804/10^8⟩
theorem cell2535_ok : cell2535.linearCheck = true ∨ cell2535.check = true :=
  Or.inl (by decide +kernel)

def cell2536 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 13, 13], ![12, 228, 228, 324, 324], 13089970/10^8, 155622229/10^8⟩
theorem cell2536_ok : cell2536.linearCheck = true ∨ cell2536.check = true :=
  Or.inl (by decide +kernel)

def cell2537 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 16, 22], ![12, 228, 228, 396, 540], 13089970/10^8, 94684358/10^8⟩
theorem cell2537_ok : cell2537.linearCheck = true ∨ cell2537.check = true :=
  Or.inl (by decide +kernel)

def cell2538 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 17, 22], ![12, 228, 228, 420, 540], 13089970/10^8, 119837533/10^8⟩
theorem cell2538_ok : cell2538.linearCheck = true ∨ cell2538.check = true :=
  Or.inl (by decide +kernel)

def cell2539 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 18, 20], ![12, 228, 228, 444, 492], 13089970/10^8, 122455905/10^8⟩
theorem cell2539_ok : cell2539.linearCheck = true ∨ cell2539.check = true :=
  Or.inl (by decide +kernel)

def cell2540 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 18, 21], ![12, 228, 228, 444, 516], 13089970/10^8, 135233439/10^8⟩
theorem cell2540_ok : cell2540.linearCheck = true ∨ cell2540.check = true :=
  Or.inl (by decide +kernel)

def cell2541 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 18, 22], ![12, 228, 228, 444, 540], 13089970/10^8, 145937694/10^8⟩
theorem cell2541_ok : cell2541.linearCheck = true ∨ cell2541.check = true :=
  Or.inl (by decide +kernel)

def cell2542 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 19, 20], ![12, 228, 228, 468, 492], 13089970/10^8, 144416889/10^8⟩
theorem cell2542_ok : cell2542.linearCheck = true ∨ cell2542.check = true :=
  Or.inl (by decide +kernel)

def cell2543 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 19, 21], ![12, 228, 228, 468, 516], 13089970/10^8, 159151614/10^8⟩
theorem cell2543_ok : cell2543.linearCheck = true ∨ cell2543.check = true :=
  Or.inl (by decide +kernel)

def cell2544 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 19, 22], ![12, 228, 228, 468, 540], 13089970/10^8, 171180393/10^8⟩
theorem cell2544_ok : cell2544.linearCheck = true ∨ cell2544.check = true :=
  Or.inl (by decide +kernel)

def cell2545 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 20, 20], ![12, 228, 228, 492, 492], 13089970/10^8, 163972204/10^8⟩
theorem cell2545_ok : cell2545.linearCheck = true ∨ cell2545.check = true :=
  Or.inl (by decide +kernel)

def cell2546 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 20, 21], ![12, 228, 228, 492, 516], 13089970/10^8, 180766167/10^8⟩
theorem cell2546_ok : cell2546.linearCheck = true ∨ cell2546.check = true :=
  Or.inr (by decide +kernel)

def cell2547 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 20, 22], ![12, 228, 228, 492, 540], 13089970/10^8, 194500030/10^8⟩
theorem cell2547_ok : cell2547.linearCheck = true ∨ cell2547.check = true :=
  Or.inr (by decide +kernel)

def cell2548 : QuadraticCell :=
  ⟨24, ![0, 9, 9, 21, 21], ![12, 228, 228, 516, 516], 13089970/10^8, 199571785/10^8⟩
theorem cell2548_ok : cell2548.linearCheck = true ∨ cell2548.check = true :=
  Or.inr (by decide +kernel)

def cell2549 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 10, 13], ![12, 228, 252, 252, 324], 13089970/10^8, 193258103/10^8⟩
theorem cell2549_ok : cell2549.linearCheck = true ∨ cell2549.check = true :=
  Or.inr (by decide +kernel)

def cell2550 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 10, 14], ![12, 228, 252, 252, 348], 13089970/10^8, 169850924/10^8⟩
theorem cell2550_ok : cell2550.linearCheck = true ∨ cell2550.check = true :=
  Or.inl (by decide +kernel)

def cell2551 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 10, 15], ![12, 228, 252, 252, 372], 13089970/10^8, 144554239/10^8⟩
theorem cell2551_ok : cell2551.linearCheck = true ∨ cell2551.check = true :=
  Or.inl (by decide +kernel)

def cell2552 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 11, 12], ![12, 228, 252, 276, 300], 13089970/10^8, 204411317/10^8⟩
theorem cell2552_ok : cell2552.linearCheck = true ∨ cell2552.check = true :=
  Or.inr (by decide +kernel)

def cell2553 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 11, 13], ![12, 228, 252, 276, 324], 13089970/10^8, 185737072/10^8⟩
theorem cell2553_ok : cell2553.linearCheck = true ∨ cell2553.check = true :=
  Or.inr (by decide +kernel)

def cell2554 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 11, 14], ![12, 228, 252, 276, 348], 13089970/10^8, 164203121/10^8⟩
theorem cell2554_ok : cell2554.linearCheck = true ∨ cell2554.check = true :=
  Or.inl (by decide +kernel)

def cell2555 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 11, 15], ![12, 228, 252, 276, 372], 13089970/10^8, 140323698/10^8⟩
theorem cell2555_ok : cell2555.linearCheck = true ∨ cell2555.check = true :=
  Or.inl (by decide +kernel)

def cell2556 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 12, 12], ![12, 228, 252, 300, 300], 13089970/10^8, 191331141/10^8⟩
theorem cell2556_ok : cell2556.linearCheck = true ∨ cell2556.check = true :=
  Or.inr (by decide +kernel)

def cell2557 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 12, 13], ![12, 228, 252, 300, 324], 13089970/10^8, 175038293/10^8⟩
theorem cell2557_ok : cell2557.linearCheck = true ∨ cell2557.check = true :=
  Or.inl (by decide +kernel)

def cell2558 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 13, 13], ![12, 228, 252, 324, 324], 13089970/10^8, 161344877/10^8⟩
theorem cell2558_ok : cell2558.linearCheck = true ∨ cell2558.check = true :=
  Or.inl (by decide +kernel)

def cell2559 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 18, 22], ![12, 228, 252, 444, 540], 13089970/10^8, 135233439/10^8⟩
theorem cell2559_ok : cell2559.linearCheck = true ∨ cell2559.check = true :=
  Or.inl (by decide +kernel)

def cell2560 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 19, 22], ![12, 228, 252, 468, 540], 13089970/10^8, 159151614/10^8⟩
theorem cell2560_ok : cell2560.linearCheck = true ∨ cell2560.check = true :=
  Or.inl (by decide +kernel)

def cell2561 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 20, 20], ![12, 228, 252, 492, 492], 13089970/10^8, 156245067/10^8⟩
theorem cell2561_ok : cell2561.linearCheck = true ∨ cell2561.check = true :=
  Or.inl (by decide +kernel)

def cell2562 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 20, 21], ![12, 228, 252, 492, 516], 13089970/10^8, 169957404/10^8⟩
theorem cell2562_ok : cell2562.linearCheck = true ∨ cell2562.check = true :=
  Or.inl (by decide +kernel)

def cell2563 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 20, 22], ![12, 228, 252, 492, 540], 13089970/10^8, 180766167/10^8⟩
theorem cell2563_ok : cell2563.linearCheck = true ∨ cell2563.check = true :=
  Or.inr (by decide +kernel)

def cell2564 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 21, 21], ![12, 228, 252, 516, 516], 13089970/10^8, 186337019/10^8⟩
theorem cell2564_ok : cell2564.linearCheck = true ∨ cell2564.check = true :=
  Or.inr (by decide +kernel)

def cell2565 : QuadraticCell :=
  ⟨24, ![0, 9, 10, 21, 22], ![12, 228, 252, 516, 540], 13089970/10^8, 199571785/10^8⟩
theorem cell2565_ok : cell2565.linearCheck = true ∨ cell2565.check = true :=
  Or.inr (by decide +kernel)

def cell2566 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 11, 12], ![12, 228, 276, 276, 300], 13089970/10^8, 197778045/10^8⟩
theorem cell2566_ok : cell2566.linearCheck = true ∨ cell2566.check = true :=
  Or.inr (by decide +kernel)

def cell2567 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 11, 13], ![12, 228, 276, 276, 324], 13089970/10^8, 181688724/10^8⟩
theorem cell2567_ok : cell2567.linearCheck = true ∨ cell2567.check = true :=
  Or.inr (by decide +kernel)

def cell2568 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 11, 14], ![12, 228, 276, 276, 348], 13089970/10^8, 162600617/10^8⟩
theorem cell2568_ok : cell2568.linearCheck = true ∨ cell2568.check = true :=
  Or.inl (by decide +kernel)

def cell2569 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 11, 15], ![12, 228, 276, 276, 372], 13089970/10^8, 140884773/10^8⟩
theorem cell2569_ok : cell2569.linearCheck = true ∨ cell2569.check = true :=
  Or.inl (by decide +kernel)

def cell2570 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 12, 12], ![12, 228, 276, 300, 300], 13089970/10^8, 187766608/10^8⟩
theorem cell2570_ok : cell2570.linearCheck = true ∨ cell2570.check = true :=
  Or.inr (by decide +kernel)

def cell2571 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 12, 13], ![12, 228, 276, 300, 324], 13089970/10^8, 174549310/10^8⟩
theorem cell2571_ok : cell2571.linearCheck = true ∨ cell2571.check = true :=
  Or.inl (by decide +kernel)

def cell2572 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 13, 13], ![12, 228, 276, 324, 324], 13089970/10^8, 164443276/10^8⟩
theorem cell2572_ok : cell2572.linearCheck = true ∨ cell2572.check = true :=
  Or.inl (by decide +kernel)

def cell2573 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 18, 22], ![12, 228, 276, 444, 540], 13089970/10^8, 135815545/10^8⟩
theorem cell2573_ok : cell2573.linearCheck = true ∨ cell2573.check = true :=
  Or.inl (by decide +kernel)

def cell2574 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 19, 22], ![12, 228, 276, 468, 540], 13089970/10^8, 157497720/10^8⟩
theorem cell2574_ok : cell2574.linearCheck = true ∨ cell2574.check = true :=
  Or.inl (by decide +kernel)

def cell2575 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 20, 20], ![12, 228, 276, 492, 492], 13089970/10^8, 159442599/10^8⟩
theorem cell2575_ok : cell2575.linearCheck = true ∨ cell2575.check = true :=
  Or.inl (by decide +kernel)

def cell2576 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 20, 21], ![12, 228, 276, 492, 516], 13089970/10^8, 169453760/10^8⟩
theorem cell2576_ok : cell2576.linearCheck = true ∨ cell2576.check = true :=
  Or.inl (by decide +kernel)

def cell2577 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 20, 22], ![12, 228, 276, 492, 540], 13089970/10^8, 176603906/10^8⟩
theorem cell2577_ok : cell2577.linearCheck = true ∨ cell2577.check = true :=
  Or.inl (by decide +kernel)

def cell2578 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 21, 21], ![12, 228, 276, 516, 516], 13089970/10^8, 182675061/10^8⟩
theorem cell2578_ok : cell2578.linearCheck = true ∨ cell2578.check = true :=
  Or.inr (by decide +kernel)

def cell2579 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 21, 22], ![12, 228, 276, 516, 540], 13089970/10^8, 192772057/10^8⟩
theorem cell2579_ok : cell2579.linearCheck = true ∨ cell2579.check = true :=
  Or.inr (by decide +kernel)

def cell2580 : QuadraticCell :=
  ⟨24, ![0, 9, 11, 22, 22], ![12, 228, 276, 540, 540], 13089970/10^8, 205705908/10^8⟩
theorem cell2580_ok : cell2580.linearCheck = true ∨ cell2580.check = true :=
  Or.inr (by decide +kernel)

def cell2581 : QuadraticCell :=
  ⟨24, ![0, 9, 12, 12, 12], ![12, 228, 300, 300, 300], 13089970/10^8, 180995608/10^8⟩
theorem cell2581_ok : cell2581.linearCheck = true ∨ cell2581.check = true :=
  Or.inr (by decide +kernel)

def cell2582 : QuadraticCell :=
  ⟨24, ![0, 9, 12, 12, 13], ![12, 228, 300, 300, 324], 13089970/10^8, 171134735/10^8⟩
theorem cell2582_ok : cell2582.linearCheck = true ∨ cell2582.check = true :=
  Or.inl (by decide +kernel)

def cell2583 : QuadraticCell :=
  ⟨24, ![0, 9, 12, 13, 13], ![12, 228, 300, 324, 324], 13089970/10^8, 164856762/10^8⟩
theorem cell2583_ok : cell2583.linearCheck = true ∨ cell2583.check = true :=
  Or.inl (by decide +kernel)

def cell2584 : QuadraticCell :=
  ⟨24, ![0, 9, 12, 18, 20], ![12, 228, 300, 444, 492], 13089970/10^8, 150925616/10^8⟩
theorem cell2584_ok : cell2584.linearCheck = true ∨ cell2584.check = true :=
  Or.inl (by decide +kernel)

def cell2585 : QuadraticCell :=
  ⟨24, ![0, 9, 12, 18, 21], ![12, 228, 300, 444, 516], 13089970/10^8, 150367962/10^8⟩
theorem cell2585_ok : cell2585.linearCheck = true ∨ cell2585.check = true :=
  Or.inl (by decide +kernel)

def cell2586 : QuadraticCell :=
  ⟨24, ![0, 9, 12, 19, 20], ![12, 228, 300, 468, 492], 13089970/10^8, 163221697/10^8⟩
theorem cell2586_ok : cell2586.linearCheck = true ∨ cell2586.check = true :=
  Or.inl (by decide +kernel)

def cell2587 : QuadraticCell :=
  ⟨24, ![0, 9, 12, 19, 21], ![12, 228, 300, 468, 516], 13089970/10^8, 166293923/10^8⟩
theorem cell2587_ok : cell2587.linearCheck = true ∨ cell2587.check = true :=
  Or.inl (by decide +kernel)

def cell2588 : QuadraticCell :=
  ⟨24, ![0, 9, 12, 20, 20], ![12, 228, 300, 492, 492], 13089970/10^8, 172760984/10^8⟩
theorem cell2588_ok : cell2588.linearCheck = true ∨ cell2588.check = true :=
  Or.inl (by decide +kernel)

def cell2589 : QuadraticCell :=
  ⟨24, ![0, 9, 12, 20, 21], ![12, 228, 300, 492, 516], 13089970/10^8, 179374549/10^8⟩
theorem cell2589_ok : cell2589.linearCheck = true ∨ cell2589.check = true :=
  Or.inl (by decide +kernel)

def cell2590 : QuadraticCell :=
  ⟨24, ![0, 9, 12, 20, 22], ![12, 228, 300, 492, 540], 13089970/10^8, 182945969/10^8⟩
theorem cell2590_ok : cell2590.linearCheck = true ∨ cell2590.check = true :=
  Or.inr (by decide +kernel)

def cell2591 : QuadraticCell :=
  ⟨24, ![0, 9, 12, 21, 21], ![12, 228, 300, 516, 516], 13089970/10^8, 189386026/10^8⟩
theorem cell2591_ok : cell2591.linearCheck = true ∨ cell2591.check = true :=
  Or.inr (by decide +kernel)

def cell2592 : QuadraticCell :=
  ⟨24, ![0, 9, 12, 21, 22], ![12, 228, 300, 516, 540], 13089970/10^8, 196157056/10^8⟩
theorem cell2592_ok : cell2592.linearCheck = true ∨ cell2592.check = true :=
  Or.inr (by decide +kernel)

def cell2593 : QuadraticCell :=
  ⟨24, ![0, 9, 13, 13, 13], ![12, 228, 324, 324, 324], 13089970/10^8, 162577284/10^8⟩
theorem cell2593_ok : cell2593.linearCheck = true ∨ cell2593.check = true :=
  Or.inl (by decide +kernel)

def cell2594 : QuadraticCell :=
  ⟨24, ![0, 9, 13, 18, 20], ![12, 228, 324, 444, 492], 13089970/10^8, 175126229/10^8⟩
theorem cell2594_ok : cell2594.linearCheck = true ∨ cell2594.check = true :=
  Or.inl (by decide +kernel)

def cell2595 : QuadraticCell :=
  ⟨24, ![0, 9, 13, 18, 21], ![12, 228, 324, 444, 516], 13089970/10^8, 172683800/10^8⟩
theorem cell2595_ok : cell2595.linearCheck = true ∨ cell2595.check = true :=
  Or.inl (by decide +kernel)

def cell2596 : QuadraticCell :=
  ⟨24, ![0, 9, 13, 19, 20], ![12, 228, 324, 468, 492], 13089970/10^8, 185827815/10^8⟩
theorem cell2596_ok : cell2596.linearCheck = true ∨ cell2596.check = true :=
  Or.inr (by decide +kernel)

def cell2597 : QuadraticCell :=
  ⟨24, ![0, 9, 13, 19, 21], ![12, 228, 324, 468, 516], 13089970/10^8, 186715933/10^8⟩
theorem cell2597_ok : cell2597.linearCheck = true ∨ cell2597.check = true :=
  Or.inr (by decide +kernel)

def cell2598 : QuadraticCell :=
  ⟨24, ![0, 9, 13, 20, 20], ![12, 228, 324, 492, 492], 13089970/10^8, 193350072/10^8⟩
theorem cell2598_ok : cell2598.linearCheck = true ∨ cell2598.check = true :=
  Or.inr (by decide +kernel)

def cell2599 : QuadraticCell :=
  ⟨24, ![0, 9, 13, 20, 21], ![12, 228, 324, 492, 516], 13089970/10^8, 197564263/10^8⟩
theorem cell2599_ok : cell2599.linearCheck = true ∨ cell2599.check = true :=
  Or.inr (by decide +kernel)

def cell2600 : QuadraticCell :=
  ⟨24, ![0, 9, 13, 20, 22], ![12, 228, 324, 492, 540], 13089970/10^8, 198398270/10^8⟩
theorem cell2600_ok : cell2600.linearCheck = true ∨ cell2600.check = true :=
  Or.inr (by decide +kernel)

def cell2601 : QuadraticCell :=
  ⟨24, ![0, 9, 13, 21, 21], ![12, 228, 324, 516, 516], 13089970/10^8, 205041441/10^8⟩
theorem cell2601_ok : cell2601.linearCheck = true ∨ cell2601.check = true :=
  Or.inr (by decide +kernel)

def cell2602 : QuadraticCell :=
  ⟨24, ![0, 9, 13, 21, 22], ![12, 228, 324, 516, 540], 13089970/10^8, 209018548/10^8⟩
theorem cell2602_ok : cell2602.linearCheck = true ∨ cell2602.check = true :=
  Or.inr (by decide +kernel)

def cell2603 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 14, 16], ![12, 228, 348, 348, 396], 13089970/10^8, 160025853/10^8⟩
theorem cell2603_ok : cell2603.linearCheck = true ∨ cell2603.check = true :=
  Or.inl (by decide +kernel)

def cell2604 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 14, 17], ![12, 228, 348, 348, 420], 13089970/10^8, 155867487/10^8⟩
theorem cell2604_ok : cell2604.linearCheck = true ∨ cell2604.check = true :=
  Or.inl (by decide +kernel)

def cell2605 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 14, 18], ![12, 228, 348, 348, 444], 13089970/10^8, 149216940/10^8⟩
theorem cell2605_ok : cell2605.linearCheck = true ∨ cell2605.check = true :=
  Or.inl (by decide +kernel)

def cell2606 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 14, 19], ![12, 228, 348, 348, 468], 13089970/10^8, 140212732/10^8⟩
theorem cell2606_ok : cell2606.linearCheck = true ∨ cell2606.check = true :=
  Or.inl (by decide +kernel)

def cell2607 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 14, 20], ![12, 228, 348, 348, 492], 13089970/10^8, 129050452/10^8⟩
theorem cell2607_ok : cell2607.linearCheck = true ∨ cell2607.check = true :=
  Or.inl (by decide +kernel)

def cell2608 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 14, 21], ![12, 228, 348, 348, 516], 13089970/10^8, 115990291/10^8⟩
theorem cell2608_ok : cell2608.linearCheck = true ∨ cell2608.check = true :=
  Or.inl (by decide +kernel)

def cell2609 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 15, 16], ![12, 228, 348, 372, 396], 13089970/10^8, 169170412/10^8⟩
theorem cell2609_ok : cell2609.linearCheck = true ∨ cell2609.check = true :=
  Or.inl (by decide +kernel)

def cell2610 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 15, 17], ![12, 228, 348, 372, 420], 13089970/10^8, 168776160/10^8⟩
theorem cell2610_ok : cell2610.linearCheck = true ∨ cell2610.check = true :=
  Or.inl (by decide +kernel)

def cell2611 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 15, 18], ![12, 228, 348, 372, 444], 13089970/10^8, 165590390/10^8⟩
theorem cell2611_ok : cell2611.linearCheck = true ∨ cell2611.check = true :=
  Or.inl (by decide +kernel)

def cell2612 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 15, 19], ![12, 228, 348, 372, 468], 13089970/10^8, 159673340/10^8⟩
theorem cell2612_ok : cell2612.linearCheck = true ∨ cell2612.check = true :=
  Or.inl (by decide +kernel)

def cell2613 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 15, 20], ![12, 228, 348, 372, 492], 13089970/10^8, 151138170/10^8⟩
theorem cell2613_ok : cell2613.linearCheck = true ∨ cell2613.check = true :=
  Or.inl (by decide +kernel)

def cell2614 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 15, 21], ![12, 228, 348, 372, 516], 13089970/10^8, 140151614/10^8⟩
theorem cell2614_ok : cell2614.linearCheck = true ∨ cell2614.check = true :=
  Or.inl (by decide +kernel)

def cell2615 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 16, 16], ![12, 228, 348, 396, 396], 13089970/10^8, 175469137/10^8⟩
theorem cell2615_ok : cell2615.linearCheck = true ∨ cell2615.check = true :=
  Or.inl (by decide +kernel)

def cell2616 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 16, 17], ![12, 228, 348, 396, 420], 13089970/10^8, 178809135/10^8⟩
theorem cell2616_ok : cell2616.linearCheck = true ∨ cell2616.check = true :=
  Or.inl (by decide +kernel)

def cell2617 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 16, 18], ![12, 228, 348, 396, 444], 13089970/10^8, 179130834/10^8⟩
theorem cell2617_ok : cell2617.linearCheck = true ∨ cell2617.check = true :=
  Or.inl (by decide +kernel)

def cell2618 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 16, 19], ![12, 228, 348, 396, 468], 13089970/10^8, 176428505/10^8⟩
theorem cell2618_ok : cell2618.linearCheck = true ∨ cell2618.check = true :=
  Or.inl (by decide +kernel)

def cell2619 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 16, 20], ![12, 228, 348, 396, 492], 13089970/10^8, 170750319/10^8⟩
theorem cell2619_ok : cell2619.linearCheck = true ∨ cell2619.check = true :=
  Or.inl (by decide +kernel)

def cell2620 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 16, 21], ![12, 228, 348, 396, 516], 13089970/10^8, 162197910/10^8⟩
theorem cell2620_ok : cell2620.linearCheck = true ∨ cell2620.check = true :=
  Or.inl (by decide +kernel)

def cell2621 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 17, 17], ![12, 228, 348, 420, 420], 13089970/10^8, 185792795/10^8⟩
theorem cell2621_ok : cell2621.linearCheck = true ∨ cell2621.check = true :=
  Or.inr (by decide +kernel)

def cell2622 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 17, 18], ![12, 228, 348, 420, 444], 13089970/10^8, 189606531/10^8⟩
theorem cell2622_ok : cell2622.linearCheck = true ∨ cell2622.check = true :=
  Or.inr (by decide +kernel)

def cell2623 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 17, 19], ![12, 228, 348, 420, 468], 13089970/10^8, 190184548/10^8⟩
theorem cell2623_ok : cell2623.linearCheck = true ∨ cell2623.check = true :=
  Or.inr (by decide +kernel)

def cell2624 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 17, 20], ![12, 228, 348, 420, 492], 13089970/10^8, 187516878/10^8⟩
theorem cell2624_ok : cell2624.linearCheck = true ∨ cell2624.check = true :=
  Or.inr (by decide +kernel)

def cell2625 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 17, 21], ![12, 228, 348, 420, 516], 13089970/10^8, 181649535/10^8⟩
theorem cell2625_ok : cell2625.linearCheck = true ∨ cell2625.check = true :=
  Or.inr (by decide +kernel)

def cell2626 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 18, 18], ![12, 228, 348, 444, 444], 13089970/10^8, 196838201/10^8⟩
theorem cell2626_ok : cell2626.linearCheck = true ∨ cell2626.check = true :=
  Or.inr (by decide +kernel)

def cell2627 : QuadraticCell :=
  ⟨24, ![0, 9, 14, 18, 21], ![12, 228, 348, 444, 516], 13089970/10^8, 198120787/10^8⟩
theorem cell2627_ok : cell2627.linearCheck = true ∨ cell2627.check = true :=
  Or.inr (by decide +kernel)

def cell2628 : QuadraticCell :=
  ⟨24, ![0, 9, 15, 15, 16], ![12, 228, 372, 372, 396], 13089970/10^8, 181636863/10^8⟩
theorem cell2628_ok : cell2628.linearCheck = true ∨ cell2628.check = true :=
  Or.inr (by decide +kernel)

def cell2629 : QuadraticCell :=
  ⟨24, ![0, 9, 15, 15, 17], ![12, 228, 372, 372, 420], 13089970/10^8, 184496824/10^8⟩
theorem cell2629_ok : cell2629.linearCheck = true ∨ cell2629.check = true :=
  Or.inr (by decide +kernel)

def cell2630 : QuadraticCell :=
  ⟨24, ![0, 9, 15, 15, 18], ![12, 228, 372, 372, 444], 13089970/10^8, 184221676/10^8⟩
theorem cell2630_ok : cell2630.linearCheck = true ∨ cell2630.check = true :=
  Or.inr (by decide +kernel)

def cell2631 : QuadraticCell :=
  ⟨24, ![0, 9, 15, 15, 19], ![12, 228, 372, 372, 468], 13089970/10^8, 180816227/10^8⟩
theorem cell2631_ok : cell2631.linearCheck = true ∨ cell2631.check = true :=
  Or.inr (by decide +kernel)

def cell2632 : QuadraticCell :=
  ⟨24, ![0, 9, 15, 15, 20], ![12, 228, 372, 372, 492], 13089970/10^8, 174340014/10^8⟩
theorem cell2632_ok : cell2632.linearCheck = true ∨ cell2632.check = true :=
  Or.inl (by decide +kernel)

def cell2633 : QuadraticCell :=
  ⟨24, ![0, 9, 15, 15, 21], ![12, 228, 372, 372, 516], 13089970/10^8, 164906546/10^8⟩
theorem cell2633_ok : cell2633.linearCheck = true ∨ cell2633.check = true :=
  Or.inl (by decide +kernel)

def cell2634 : QuadraticCell :=
  ⟨24, ![0, 9, 15, 16, 16], ![12, 228, 372, 396, 396], 13089970/10^8, 190995457/10^8⟩
theorem cell2634_ok : cell2634.linearCheck = true ∨ cell2634.check = true :=
  Or.inr (by decide +kernel)

def cell2635 : QuadraticCell :=
  ⟨24, ![0, 9, 15, 16, 21], ![12, 228, 372, 396, 516], 13089970/10^8, 187553675/10^8⟩
theorem cell2635_ok : cell2635.linearCheck = true ∨ cell2635.check = true :=
  Or.inr (by decide +kernel)

def cell2636 : QuadraticCell :=
  ⟨24, ![0, 9, 20, 20, 20], ![12, 228, 492, 492, 492], 13089970/10^8, 344078234/10^8⟩
theorem cell2636_ok : cell2636.linearCheck = true ∨ cell2636.check = true :=
  Or.inl (by decide +kernel)

def cell2637 : QuadraticCell :=
  ⟨24, ![0, 9, 20, 20, 21], ![12, 228, 492, 492, 516], 13089970/10^8, 352390912/10^8⟩
theorem cell2637_ok : cell2637.linearCheck = true ∨ cell2637.check = true :=
  Or.inl (by decide +kernel)

def cell2638 : QuadraticCell :=
  ⟨24, ![0, 9, 20, 21, 21], ![12, 228, 492, 516, 516], 13089970/10^8, 362397358/10^8⟩
theorem cell2638_ok : cell2638.linearCheck = true ∨ cell2638.check = true :=
  Or.inl (by decide +kernel)

def cell2639 : QuadraticCell :=
  ⟨24, ![0, 9, 21, 21, 21], ![12, 228, 516, 516, 516], 13089970/10^8, 373961632/10^8⟩
theorem cell2639_ok : cell2639.linearCheck = true ∨ cell2639.check = true :=
  Or.inl (by decide +kernel)

def cell2640 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 10, 13], ![12, 252, 252, 252, 324], 13089970/10^8, 192522468/10^8⟩
theorem cell2640_ok : cell2640.linearCheck = true ∨ cell2640.check = true :=
  Or.inr (by decide +kernel)

def cell2641 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 10, 14], ![12, 252, 252, 252, 348], 13089970/10^8, 171017619/10^8⟩
theorem cell2641_ok : cell2641.linearCheck = true ∨ cell2641.check = true :=
  Or.inl (by decide +kernel)

def cell2642 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 10, 15], ![12, 252, 252, 252, 372], 13089970/10^8, 147127086/10^8⟩
theorem cell2642_ok : cell2642.linearCheck = true ∨ cell2642.check = true :=
  Or.inl (by decide +kernel)

def cell2643 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 11, 12], ![12, 252, 252, 276, 300], 13089970/10^8, 204579946/10^8⟩
theorem cell2643_ok : cell2643.linearCheck = true ∨ cell2643.check = true :=
  Or.inr (by decide +kernel)

def cell2644 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 11, 13], ![12, 252, 252, 276, 324], 13089970/10^8, 188496661/10^8⟩
theorem cell2644_ok : cell2644.linearCheck = true ∨ cell2644.check = true :=
  Or.inr (by decide +kernel)

def cell2645 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 11, 14], ![12, 252, 252, 276, 348], 13089970/10^8, 169342492/10^8⟩
theorem cell2645_ok : cell2645.linearCheck = true ∨ cell2645.check = true :=
  Or.inl (by decide +kernel)

def cell2646 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 11, 15], ![12, 252, 252, 276, 372], 13089970/10^8, 147504972/10^8⟩
theorem cell2646_ok : cell2646.linearCheck = true ∨ cell2646.check = true :=
  Or.inl (by decide +kernel)

def cell2647 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 12, 12], ![12, 252, 252, 300, 300], 13089970/10^8, 194568593/10^8⟩
theorem cell2647_ok : cell2647.linearCheck = true ∨ cell2647.check = true :=
  Or.inr (by decide +kernel)

def cell2648 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 12, 13], ![12, 252, 252, 300, 324], 13089970/10^8, 181249825/10^8⟩
theorem cell2648_ok : cell2648.linearCheck = true ∨ cell2648.check = true :=
  Or.inr (by decide +kernel)

def cell2649 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 12, 14], ![12, 252, 252, 300, 348], 13089970/10^8, 164856762/10^8⟩
theorem cell2649_ok : cell2649.linearCheck = true ∨ cell2649.check = true :=
  Or.inl (by decide +kernel)

def cell2650 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 12, 15], ![12, 252, 252, 300, 372], 13089970/10^8, 145678934/10^8⟩
theorem cell2650_ok : cell2650.linearCheck = true ∨ cell2650.check = true :=
  Or.inl (by decide +kernel)

def cell2651 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 13, 13], ![12, 252, 252, 324, 324], 13089970/10^8, 170906488/10^8⟩
theorem cell2651_ok : cell2651.linearCheck = true ∨ cell2651.check = true :=
  Or.inl (by decide +kernel)

def cell2652 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 13, 14], ![12, 252, 252, 324, 348], 13089970/10^8, 157644554/10^8⟩
theorem cell2652_ok : cell2652.linearCheck = true ∨ cell2652.check = true :=
  Or.inl (by decide +kernel)

def cell2653 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 13, 15], ![12, 252, 252, 324, 372], 13089970/10^8, 141692518/10^8⟩
theorem cell2653_ok : cell2653.linearCheck = true ∨ cell2653.check = true :=
  Or.inl (by decide +kernel)

def cell2654 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 14, 14], ![12, 252, 252, 348, 348], 13089970/10^8, 147842991/10^8⟩
theorem cell2654_ok : cell2654.linearCheck = true ∨ cell2654.check = true :=
  Or.inl (by decide +kernel)

def cell2655 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 14, 15], ![12, 252, 252, 348, 372], 13089970/10^8, 135643058/10^8⟩
theorem cell2655_ok : cell2655.linearCheck = true ∨ cell2655.check = true :=
  Or.inl (by decide +kernel)

def cell2656 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 15, 15], ![12, 252, 252, 372, 372], 13089970/10^8, 127685141/10^8⟩
theorem cell2656_ok : cell2656.linearCheck = true ∨ cell2656.check = true :=
  Or.inl (by decide +kernel)

def cell2657 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 20, 20], ![12, 252, 252, 492, 492], 13089970/10^8, 152647060/10^8⟩
theorem cell2657_ok : cell2657.linearCheck = true ∨ cell2657.check = true :=
  Or.inl (by decide +kernel)

def cell2658 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 20, 21], ![12, 252, 252, 492, 516], 13089970/10^8, 162657919/10^8⟩
theorem cell2658_ok : cell2658.linearCheck = true ∨ cell2658.check = true :=
  Or.inl (by decide +kernel)

def cell2659 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 20, 22], ![12, 252, 252, 492, 540], 13089970/10^8, 169957404/10^8⟩
theorem cell2659_ok : cell2659.linearCheck = true ∨ cell2659.check = true :=
  Or.inl (by decide +kernel)

def cell2660 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 21, 21], ![12, 252, 252, 516, 516], 13089970/10^8, 176002951/10^8⟩
theorem cell2660_ok : cell2660.linearCheck = true ∨ cell2660.check = true :=
  Or.inl (by decide +kernel)

def cell2661 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 21, 22], ![12, 252, 252, 516, 540], 13089970/10^8, 186337019/10^8⟩
theorem cell2661_ok : cell2661.linearCheck = true ∨ cell2661.check = true :=
  Or.inr (by decide +kernel)

def cell2662 : QuadraticCell :=
  ⟨24, ![0, 10, 10, 22, 22], ![12, 252, 252, 540, 540], 13089970/10^8, 199571785/10^8⟩
theorem cell2662_ok : cell2662.linearCheck = true ∨ cell2662.check = true :=
  Or.inr (by decide +kernel)

def cell2663 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 11, 12], ![12, 252, 276, 276, 300], 13089970/10^8, 201250212/10^8⟩
theorem cell2663_ok : cell2663.linearCheck = true ∨ cell2663.check = true :=
  Or.inr (by decide +kernel)

def cell2664 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 11, 13], ![12, 252, 276, 276, 324], 13089970/10^8, 188042677/10^8⟩
theorem cell2664_ok : cell2664.linearCheck = true ∨ cell2664.check = true :=
  Or.inr (by decide +kernel)

def cell2665 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 11, 14], ![12, 252, 276, 276, 348], 13089970/10^8, 171667412/10^8⟩
theorem cell2665_ok : cell2665.linearCheck = true ∨ cell2665.check = true :=
  Or.inl (by decide +kernel)

def cell2666 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 11, 15], ![12, 252, 276, 276, 372], 13089970/10^8, 152420539/10^8⟩
theorem cell2666_ok : cell2666.linearCheck = true ∨ cell2666.check = true :=
  Or.inl (by decide +kernel)

def cell2667 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 12, 12], ![12, 252, 276, 300, 300], 13089970/10^8, 194479192/10^8⟩
theorem cell2667_ok : cell2667.linearCheck = true ∨ cell2667.check = true :=
  Or.inr (by decide +kernel)

def cell2668 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 12, 13], ![12, 252, 276, 300, 324], 13089970/10^8, 184382975/10^8⟩
theorem cell2668_ok : cell2668.linearCheck = true ∨ cell2668.check = true :=
  Or.inr (by decide +kernel)

def cell2669 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 12, 14], ![12, 252, 276, 300, 348], 13089970/10^8, 171134735/10^8⟩
theorem cell2669_ok : cell2669.linearCheck = true ∨ cell2669.check = true :=
  Or.inl (by decide +kernel)

def cell2670 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 12, 15], ![12, 252, 276, 300, 372], 13089970/10^8, 154961870/10^8⟩
theorem cell2670_ok : cell2670.linearCheck = true ∨ cell2670.check = true :=
  Or.inl (by decide +kernel)

def cell2671 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 13, 13], ![12, 252, 276, 324, 324], 13089970/10^8, 177580895/10^8⟩
theorem cell2671_ok : cell2671.linearCheck = true ∨ cell2671.check = true :=
  Or.inl (by decide +kernel)

def cell2672 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 13, 14], ![12, 252, 276, 324, 348], 13089970/10^8, 167754330/10^8⟩
theorem cell2672_ok : cell2672.linearCheck = true ∨ cell2672.check = true :=
  Or.inl (by decide +kernel)

def cell2673 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 13, 15], ![12, 252, 276, 324, 372], 13089970/10^8, 155074055/10^8⟩
theorem cell2673_ok : cell2673.linearCheck = true ∨ cell2673.check = true :=
  Or.inl (by decide +kernel)

def cell2674 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 14, 14], ![12, 252, 276, 348, 348], 13089970/10^8, 161589056/10^8⟩
theorem cell2674_ok : cell2674.linearCheck = true ∨ cell2674.check = true :=
  Or.inl (by decide +kernel)

def cell2675 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 14, 15], ![12, 252, 276, 348, 372], 13089970/10^8, 152754690/10^8⟩
theorem cell2675_ok : cell2675.linearCheck = true ∨ cell2675.check = true :=
  Or.inl (by decide +kernel)

def cell2676 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 15, 15], ![12, 252, 276, 372, 372], 13089970/10^8, 148053824/10^8⟩
theorem cell2676_ok : cell2676.linearCheck = true ∨ cell2676.check = true :=
  Or.inl (by decide +kernel)

def cell2677 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 20, 20], ![12, 252, 276, 492, 492], 13089970/10^8, 160084576/10^8⟩
theorem cell2677_ok : cell2677.linearCheck = true ∨ cell2677.check = true :=
  Or.inl (by decide +kernel)

def cell2678 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 20, 21], ![12, 252, 276, 492, 516], 13089970/10^8, 166142050/10^8⟩
theorem cell2678_ok : cell2678.linearCheck = true ∨ cell2678.check = true :=
  Or.inl (by decide +kernel)

def cell2679 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 20, 22], ![12, 252, 276, 492, 540], 13089970/10^8, 169453760/10^8⟩
theorem cell2679_ok : cell2679.linearCheck = true ∨ cell2679.check = true :=
  Or.inl (by decide +kernel)

def cell2680 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 21, 21], ![12, 252, 276, 516, 516], 13089970/10^8, 175904114/10^8⟩
theorem cell2680_ok : cell2680.linearCheck = true ∨ cell2680.check = true :=
  Or.inl (by decide +kernel)

def cell2681 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 21, 22], ![12, 252, 276, 516, 540], 13089970/10^8, 182675061/10^8⟩
theorem cell2681_ok : cell2681.linearCheck = true ∨ cell2681.check = true :=
  Or.inr (by decide +kernel)

def cell2682 : QuadraticCell :=
  ⟨24, ![0, 10, 11, 22, 22], ![12, 252, 276, 540, 540], 13089970/10^8, 192772057/10^8⟩
theorem cell2682_ok : cell2682.linearCheck = true ∨ cell2682.check = true :=
  Or.inr (by decide +kernel)

def cell2683 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 12, 12], ![12, 252, 300, 300, 300], 13089970/10^8, 191064468/10^8⟩
theorem cell2683_ok : cell2683.linearCheck = true ∨ cell2683.check = true :=
  Or.inr (by decide +kernel)

def cell2684 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 12, 13], ![12, 252, 300, 300, 324], 13089970/10^8, 184382975/10^8⟩
theorem cell2684_ok : cell2684.linearCheck = true ∨ cell2684.check = true :=
  Or.inr (by decide +kernel)

def cell2685 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 12, 14], ![12, 252, 300, 300, 348], 13089970/10^8, 174549310/10^8⟩
theorem cell2685_ok : cell2685.linearCheck = true ∨ cell2685.check = true :=
  Or.inl (by decide +kernel)

def cell2686 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 12, 15], ![12, 252, 300, 300, 372], 13089970/10^8, 161732211/10^8⟩
theorem cell2686_ok : cell2686.linearCheck = true ∨ cell2686.check = true :=
  Or.inl (by decide +kernel)

def cell2687 : QuadraticCell :=
  ⟨24, ![0, 10, 12, 12, 16], ![12, 252, 300, 300, 396], 13089970/10^8, 146151810/10^8⟩
theorem cell2687_ok : cell2687.linearCheck = true ∨ cell2687.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell2304, cell2305, cell2306, cell2307, cell2308, cell2309, cell2310, cell2311, cell2312, cell2313, cell2314, cell2315]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2304_ok
  · exact cell2305_ok
  · exact cell2306_ok
  · exact cell2307_ok
  · exact cell2308_ok
  · exact cell2309_ok
  · exact cell2310_ok
  · exact cell2311_ok
  · exact cell2312_ok
  · exact cell2313_ok
  · exact cell2314_ok
  · exact cell2315_ok

def part1 : List QuadraticCell := [cell2316, cell2317, cell2318, cell2319, cell2320, cell2321, cell2322, cell2323, cell2324, cell2325, cell2326, cell2327]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2316_ok
  · exact cell2317_ok
  · exact cell2318_ok
  · exact cell2319_ok
  · exact cell2320_ok
  · exact cell2321_ok
  · exact cell2322_ok
  · exact cell2323_ok
  · exact cell2324_ok
  · exact cell2325_ok
  · exact cell2326_ok
  · exact cell2327_ok

def part2 : List QuadraticCell := [cell2328, cell2329, cell2330, cell2331, cell2332, cell2333, cell2334, cell2335, cell2336, cell2337, cell2338, cell2339]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2328_ok
  · exact cell2329_ok
  · exact cell2330_ok
  · exact cell2331_ok
  · exact cell2332_ok
  · exact cell2333_ok
  · exact cell2334_ok
  · exact cell2335_ok
  · exact cell2336_ok
  · exact cell2337_ok
  · exact cell2338_ok
  · exact cell2339_ok

def part3 : List QuadraticCell := [cell2340, cell2341, cell2342, cell2343, cell2344, cell2345, cell2346, cell2347, cell2348, cell2349, cell2350, cell2351]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2340_ok
  · exact cell2341_ok
  · exact cell2342_ok
  · exact cell2343_ok
  · exact cell2344_ok
  · exact cell2345_ok
  · exact cell2346_ok
  · exact cell2347_ok
  · exact cell2348_ok
  · exact cell2349_ok
  · exact cell2350_ok
  · exact cell2351_ok

def part4 : List QuadraticCell := [cell2352, cell2353, cell2354, cell2355, cell2356, cell2357, cell2358, cell2359, cell2360, cell2361, cell2362, cell2363]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2352_ok
  · exact cell2353_ok
  · exact cell2354_ok
  · exact cell2355_ok
  · exact cell2356_ok
  · exact cell2357_ok
  · exact cell2358_ok
  · exact cell2359_ok
  · exact cell2360_ok
  · exact cell2361_ok
  · exact cell2362_ok
  · exact cell2363_ok

def part5 : List QuadraticCell := [cell2364, cell2365, cell2366, cell2367, cell2368, cell2369, cell2370, cell2371, cell2372, cell2373, cell2374, cell2375]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2364_ok
  · exact cell2365_ok
  · exact cell2366_ok
  · exact cell2367_ok
  · exact cell2368_ok
  · exact cell2369_ok
  · exact cell2370_ok
  · exact cell2371_ok
  · exact cell2372_ok
  · exact cell2373_ok
  · exact cell2374_ok
  · exact cell2375_ok

def part6 : List QuadraticCell := [cell2376, cell2377, cell2378, cell2379, cell2380, cell2381, cell2382, cell2383, cell2384, cell2385, cell2386, cell2387]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2376_ok
  · exact cell2377_ok
  · exact cell2378_ok
  · exact cell2379_ok
  · exact cell2380_ok
  · exact cell2381_ok
  · exact cell2382_ok
  · exact cell2383_ok
  · exact cell2384_ok
  · exact cell2385_ok
  · exact cell2386_ok
  · exact cell2387_ok

def part7 : List QuadraticCell := [cell2388, cell2389, cell2390, cell2391, cell2392, cell2393, cell2394, cell2395, cell2396, cell2397, cell2398, cell2399]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2388_ok
  · exact cell2389_ok
  · exact cell2390_ok
  · exact cell2391_ok
  · exact cell2392_ok
  · exact cell2393_ok
  · exact cell2394_ok
  · exact cell2395_ok
  · exact cell2396_ok
  · exact cell2397_ok
  · exact cell2398_ok
  · exact cell2399_ok

def part8 : List QuadraticCell := [cell2400, cell2401, cell2402, cell2403, cell2404, cell2405, cell2406, cell2407, cell2408, cell2409, cell2410, cell2411]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2400_ok
  · exact cell2401_ok
  · exact cell2402_ok
  · exact cell2403_ok
  · exact cell2404_ok
  · exact cell2405_ok
  · exact cell2406_ok
  · exact cell2407_ok
  · exact cell2408_ok
  · exact cell2409_ok
  · exact cell2410_ok
  · exact cell2411_ok

def part9 : List QuadraticCell := [cell2412, cell2413, cell2414, cell2415, cell2416, cell2417, cell2418, cell2419, cell2420, cell2421, cell2422, cell2423]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2412_ok
  · exact cell2413_ok
  · exact cell2414_ok
  · exact cell2415_ok
  · exact cell2416_ok
  · exact cell2417_ok
  · exact cell2418_ok
  · exact cell2419_ok
  · exact cell2420_ok
  · exact cell2421_ok
  · exact cell2422_ok
  · exact cell2423_ok

def part10 : List QuadraticCell := [cell2424, cell2425, cell2426, cell2427, cell2428, cell2429, cell2430, cell2431, cell2432, cell2433, cell2434, cell2435]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2424_ok
  · exact cell2425_ok
  · exact cell2426_ok
  · exact cell2427_ok
  · exact cell2428_ok
  · exact cell2429_ok
  · exact cell2430_ok
  · exact cell2431_ok
  · exact cell2432_ok
  · exact cell2433_ok
  · exact cell2434_ok
  · exact cell2435_ok

def part11 : List QuadraticCell := [cell2436, cell2437, cell2438, cell2439, cell2440, cell2441, cell2442, cell2443, cell2444, cell2445, cell2446, cell2447]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2436_ok
  · exact cell2437_ok
  · exact cell2438_ok
  · exact cell2439_ok
  · exact cell2440_ok
  · exact cell2441_ok
  · exact cell2442_ok
  · exact cell2443_ok
  · exact cell2444_ok
  · exact cell2445_ok
  · exact cell2446_ok
  · exact cell2447_ok

def part12 : List QuadraticCell := [cell2448, cell2449, cell2450, cell2451, cell2452, cell2453, cell2454, cell2455, cell2456, cell2457, cell2458, cell2459]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2448_ok
  · exact cell2449_ok
  · exact cell2450_ok
  · exact cell2451_ok
  · exact cell2452_ok
  · exact cell2453_ok
  · exact cell2454_ok
  · exact cell2455_ok
  · exact cell2456_ok
  · exact cell2457_ok
  · exact cell2458_ok
  · exact cell2459_ok

def part13 : List QuadraticCell := [cell2460, cell2461, cell2462, cell2463, cell2464, cell2465, cell2466, cell2467, cell2468, cell2469, cell2470, cell2471]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2460_ok
  · exact cell2461_ok
  · exact cell2462_ok
  · exact cell2463_ok
  · exact cell2464_ok
  · exact cell2465_ok
  · exact cell2466_ok
  · exact cell2467_ok
  · exact cell2468_ok
  · exact cell2469_ok
  · exact cell2470_ok
  · exact cell2471_ok

def part14 : List QuadraticCell := [cell2472, cell2473, cell2474, cell2475, cell2476, cell2477, cell2478, cell2479, cell2480, cell2481, cell2482, cell2483]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2472_ok
  · exact cell2473_ok
  · exact cell2474_ok
  · exact cell2475_ok
  · exact cell2476_ok
  · exact cell2477_ok
  · exact cell2478_ok
  · exact cell2479_ok
  · exact cell2480_ok
  · exact cell2481_ok
  · exact cell2482_ok
  · exact cell2483_ok

def part15 : List QuadraticCell := [cell2484, cell2485, cell2486, cell2487, cell2488, cell2489, cell2490, cell2491, cell2492, cell2493, cell2494, cell2495]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2484_ok
  · exact cell2485_ok
  · exact cell2486_ok
  · exact cell2487_ok
  · exact cell2488_ok
  · exact cell2489_ok
  · exact cell2490_ok
  · exact cell2491_ok
  · exact cell2492_ok
  · exact cell2493_ok
  · exact cell2494_ok
  · exact cell2495_ok

def part16 : List QuadraticCell := [cell2496, cell2497, cell2498, cell2499, cell2500, cell2501, cell2502, cell2503, cell2504, cell2505, cell2506, cell2507]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2496_ok
  · exact cell2497_ok
  · exact cell2498_ok
  · exact cell2499_ok
  · exact cell2500_ok
  · exact cell2501_ok
  · exact cell2502_ok
  · exact cell2503_ok
  · exact cell2504_ok
  · exact cell2505_ok
  · exact cell2506_ok
  · exact cell2507_ok

def part17 : List QuadraticCell := [cell2508, cell2509, cell2510, cell2511, cell2512, cell2513, cell2514, cell2515, cell2516, cell2517, cell2518, cell2519]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2508_ok
  · exact cell2509_ok
  · exact cell2510_ok
  · exact cell2511_ok
  · exact cell2512_ok
  · exact cell2513_ok
  · exact cell2514_ok
  · exact cell2515_ok
  · exact cell2516_ok
  · exact cell2517_ok
  · exact cell2518_ok
  · exact cell2519_ok

def part18 : List QuadraticCell := [cell2520, cell2521, cell2522, cell2523, cell2524, cell2525, cell2526, cell2527, cell2528, cell2529, cell2530, cell2531]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2520_ok
  · exact cell2521_ok
  · exact cell2522_ok
  · exact cell2523_ok
  · exact cell2524_ok
  · exact cell2525_ok
  · exact cell2526_ok
  · exact cell2527_ok
  · exact cell2528_ok
  · exact cell2529_ok
  · exact cell2530_ok
  · exact cell2531_ok

def part19 : List QuadraticCell := [cell2532, cell2533, cell2534, cell2535, cell2536, cell2537, cell2538, cell2539, cell2540, cell2541, cell2542, cell2543]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2532_ok
  · exact cell2533_ok
  · exact cell2534_ok
  · exact cell2535_ok
  · exact cell2536_ok
  · exact cell2537_ok
  · exact cell2538_ok
  · exact cell2539_ok
  · exact cell2540_ok
  · exact cell2541_ok
  · exact cell2542_ok
  · exact cell2543_ok

def part20 : List QuadraticCell := [cell2544, cell2545, cell2546, cell2547, cell2548, cell2549, cell2550, cell2551, cell2552, cell2553, cell2554, cell2555]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2544_ok
  · exact cell2545_ok
  · exact cell2546_ok
  · exact cell2547_ok
  · exact cell2548_ok
  · exact cell2549_ok
  · exact cell2550_ok
  · exact cell2551_ok
  · exact cell2552_ok
  · exact cell2553_ok
  · exact cell2554_ok
  · exact cell2555_ok

def part21 : List QuadraticCell := [cell2556, cell2557, cell2558, cell2559, cell2560, cell2561, cell2562, cell2563, cell2564, cell2565, cell2566, cell2567]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2556_ok
  · exact cell2557_ok
  · exact cell2558_ok
  · exact cell2559_ok
  · exact cell2560_ok
  · exact cell2561_ok
  · exact cell2562_ok
  · exact cell2563_ok
  · exact cell2564_ok
  · exact cell2565_ok
  · exact cell2566_ok
  · exact cell2567_ok

def part22 : List QuadraticCell := [cell2568, cell2569, cell2570, cell2571, cell2572, cell2573, cell2574, cell2575, cell2576, cell2577, cell2578, cell2579]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2568_ok
  · exact cell2569_ok
  · exact cell2570_ok
  · exact cell2571_ok
  · exact cell2572_ok
  · exact cell2573_ok
  · exact cell2574_ok
  · exact cell2575_ok
  · exact cell2576_ok
  · exact cell2577_ok
  · exact cell2578_ok
  · exact cell2579_ok

def part23 : List QuadraticCell := [cell2580, cell2581, cell2582, cell2583, cell2584, cell2585, cell2586, cell2587, cell2588, cell2589, cell2590, cell2591]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2580_ok
  · exact cell2581_ok
  · exact cell2582_ok
  · exact cell2583_ok
  · exact cell2584_ok
  · exact cell2585_ok
  · exact cell2586_ok
  · exact cell2587_ok
  · exact cell2588_ok
  · exact cell2589_ok
  · exact cell2590_ok
  · exact cell2591_ok

def part24 : List QuadraticCell := [cell2592, cell2593, cell2594, cell2595, cell2596, cell2597, cell2598, cell2599, cell2600, cell2601, cell2602, cell2603]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2592_ok
  · exact cell2593_ok
  · exact cell2594_ok
  · exact cell2595_ok
  · exact cell2596_ok
  · exact cell2597_ok
  · exact cell2598_ok
  · exact cell2599_ok
  · exact cell2600_ok
  · exact cell2601_ok
  · exact cell2602_ok
  · exact cell2603_ok

def part25 : List QuadraticCell := [cell2604, cell2605, cell2606, cell2607, cell2608, cell2609, cell2610, cell2611, cell2612, cell2613, cell2614, cell2615]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2604_ok
  · exact cell2605_ok
  · exact cell2606_ok
  · exact cell2607_ok
  · exact cell2608_ok
  · exact cell2609_ok
  · exact cell2610_ok
  · exact cell2611_ok
  · exact cell2612_ok
  · exact cell2613_ok
  · exact cell2614_ok
  · exact cell2615_ok

def part26 : List QuadraticCell := [cell2616, cell2617, cell2618, cell2619, cell2620, cell2621, cell2622, cell2623, cell2624, cell2625, cell2626, cell2627]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2616_ok
  · exact cell2617_ok
  · exact cell2618_ok
  · exact cell2619_ok
  · exact cell2620_ok
  · exact cell2621_ok
  · exact cell2622_ok
  · exact cell2623_ok
  · exact cell2624_ok
  · exact cell2625_ok
  · exact cell2626_ok
  · exact cell2627_ok

def part27 : List QuadraticCell := [cell2628, cell2629, cell2630, cell2631, cell2632, cell2633, cell2634, cell2635, cell2636, cell2637, cell2638, cell2639]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2628_ok
  · exact cell2629_ok
  · exact cell2630_ok
  · exact cell2631_ok
  · exact cell2632_ok
  · exact cell2633_ok
  · exact cell2634_ok
  · exact cell2635_ok
  · exact cell2636_ok
  · exact cell2637_ok
  · exact cell2638_ok
  · exact cell2639_ok

def part28 : List QuadraticCell := [cell2640, cell2641, cell2642, cell2643, cell2644, cell2645, cell2646, cell2647, cell2648, cell2649, cell2650, cell2651]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2640_ok
  · exact cell2641_ok
  · exact cell2642_ok
  · exact cell2643_ok
  · exact cell2644_ok
  · exact cell2645_ok
  · exact cell2646_ok
  · exact cell2647_ok
  · exact cell2648_ok
  · exact cell2649_ok
  · exact cell2650_ok
  · exact cell2651_ok

def part29 : List QuadraticCell := [cell2652, cell2653, cell2654, cell2655, cell2656, cell2657, cell2658, cell2659, cell2660, cell2661, cell2662, cell2663]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2652_ok
  · exact cell2653_ok
  · exact cell2654_ok
  · exact cell2655_ok
  · exact cell2656_ok
  · exact cell2657_ok
  · exact cell2658_ok
  · exact cell2659_ok
  · exact cell2660_ok
  · exact cell2661_ok
  · exact cell2662_ok
  · exact cell2663_ok

def part30 : List QuadraticCell := [cell2664, cell2665, cell2666, cell2667, cell2668, cell2669, cell2670, cell2671, cell2672, cell2673, cell2674, cell2675]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2664_ok
  · exact cell2665_ok
  · exact cell2666_ok
  · exact cell2667_ok
  · exact cell2668_ok
  · exact cell2669_ok
  · exact cell2670_ok
  · exact cell2671_ok
  · exact cell2672_ok
  · exact cell2673_ok
  · exact cell2674_ok
  · exact cell2675_ok

def part31 : List QuadraticCell := [cell2676, cell2677, cell2678, cell2679, cell2680, cell2681, cell2682, cell2683, cell2684, cell2685, cell2686, cell2687]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2676_ok
  · exact cell2677_ok
  · exact cell2678_ok
  · exact cell2679_ok
  · exact cell2680_ok
  · exact cell2681_ok
  · exact cell2682_ok
  · exact cell2683_ok
  · exact cell2684_ok
  · exact cell2685_ok
  · exact cell2686_ok
  · exact cell2687_ok

def groups : List (List QuadraticCell) := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, part31]
theorem all_physical (c : QuadraticCell) (h : c ∈ groups.flatten) (θ : Fin 5 → ℝ)
    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by
  apply c.physical_either _ θ hθ
  obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp h
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0_ok c hc
  · exact part1_ok c hc
  · exact part2_ok c hc
  · exact part3_ok c hc
  · exact part4_ok c hc
  · exact part5_ok c hc
  · exact part6_ok c hc
  · exact part7_ok c hc
  · exact part8_ok c hc
  · exact part9_ok c hc
  · exact part10_ok c hc
  · exact part11_ok c hc
  · exact part12_ok c hc
  · exact part13_ok c hc
  · exact part14_ok c hc
  · exact part15_ok c hc
  · exact part16_ok c hc
  · exact part17_ok c hc
  · exact part18_ok c hc
  · exact part19_ok c hc
  · exact part20_ok c hc
  · exact part21_ok c hc
  · exact part22_ok c hc
  · exact part23_ok c hc
  · exact part24_ok c hc
  · exact part25_ok c hc
  · exact part26_ok c hc
  · exact part27_ok c hc
  · exact part28_ok c hc
  · exact part29_ok c hc
  · exact part30_ok c hc
  · exact part31_ok c hc
run_cmd
  for ax in (← Lean.collectAxioms ``all_physical) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the physical profile batch: {ax}"
end Profiles24_2304_2688
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_2304_2688.all_physical
