module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From1920
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [1920,2304)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From1920

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_1920_2304

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell1920, cell1920_ok⟩, ⟨cell1921, cell1921_ok⟩, ⟨cell1922, cell1922_ok⟩, ⟨cell1923, cell1923_ok⟩, ⟨cell1924, cell1924_ok⟩, ⟨cell1925, cell1925_ok⟩, ⟨cell1926, cell1926_ok⟩, ⟨cell1927, cell1927_ok⟩, ⟨cell1928, cell1928_ok⟩, ⟨cell1929, cell1929_ok⟩, ⟨cell1930, cell1930_ok⟩, ⟨cell1931, cell1931_ok⟩],
  #[⟨cell1932, cell1932_ok⟩, ⟨cell1933, cell1933_ok⟩, ⟨cell1934, cell1934_ok⟩, ⟨cell1935, cell1935_ok⟩, ⟨cell1936, cell1936_ok⟩, ⟨cell1937, cell1937_ok⟩, ⟨cell1938, cell1938_ok⟩, ⟨cell1939, cell1939_ok⟩, ⟨cell1940, cell1940_ok⟩, ⟨cell1941, cell1941_ok⟩, ⟨cell1942, cell1942_ok⟩, ⟨cell1943, cell1943_ok⟩],
  #[⟨cell1944, cell1944_ok⟩, ⟨cell1945, cell1945_ok⟩, ⟨cell1946, cell1946_ok⟩, ⟨cell1947, cell1947_ok⟩, ⟨cell1948, cell1948_ok⟩, ⟨cell1949, cell1949_ok⟩, ⟨cell1950, cell1950_ok⟩, ⟨cell1951, cell1951_ok⟩, ⟨cell1952, cell1952_ok⟩, ⟨cell1953, cell1953_ok⟩, ⟨cell1954, cell1954_ok⟩, ⟨cell1955, cell1955_ok⟩],
  #[⟨cell1956, cell1956_ok⟩, ⟨cell1957, cell1957_ok⟩, ⟨cell1958, cell1958_ok⟩, ⟨cell1959, cell1959_ok⟩, ⟨cell1960, cell1960_ok⟩, ⟨cell1961, cell1961_ok⟩, ⟨cell1962, cell1962_ok⟩, ⟨cell1963, cell1963_ok⟩, ⟨cell1964, cell1964_ok⟩, ⟨cell1965, cell1965_ok⟩, ⟨cell1966, cell1966_ok⟩, ⟨cell1967, cell1967_ok⟩],
  #[⟨cell1968, cell1968_ok⟩, ⟨cell1969, cell1969_ok⟩, ⟨cell1970, cell1970_ok⟩, ⟨cell1971, cell1971_ok⟩, ⟨cell1972, cell1972_ok⟩, ⟨cell1973, cell1973_ok⟩, ⟨cell1974, cell1974_ok⟩, ⟨cell1975, cell1975_ok⟩, ⟨cell1976, cell1976_ok⟩, ⟨cell1977, cell1977_ok⟩, ⟨cell1978, cell1978_ok⟩, ⟨cell1979, cell1979_ok⟩],
  #[⟨cell1980, cell1980_ok⟩, ⟨cell1981, cell1981_ok⟩, ⟨cell1982, cell1982_ok⟩, ⟨cell1983, cell1983_ok⟩, ⟨cell1984, cell1984_ok⟩, ⟨cell1985, cell1985_ok⟩, ⟨cell1986, cell1986_ok⟩, ⟨cell1987, cell1987_ok⟩, ⟨cell1988, cell1988_ok⟩, ⟨cell1989, cell1989_ok⟩, ⟨cell1990, cell1990_ok⟩, ⟨cell1991, cell1991_ok⟩],
  #[⟨cell1992, cell1992_ok⟩, ⟨cell1993, cell1993_ok⟩, ⟨cell1994, cell1994_ok⟩, ⟨cell1995, cell1995_ok⟩, ⟨cell1996, cell1996_ok⟩, ⟨cell1997, cell1997_ok⟩, ⟨cell1998, cell1998_ok⟩, ⟨cell1999, cell1999_ok⟩, ⟨cell2000, cell2000_ok⟩, ⟨cell2001, cell2001_ok⟩, ⟨cell2002, cell2002_ok⟩, ⟨cell2003, cell2003_ok⟩],
  #[⟨cell2004, cell2004_ok⟩, ⟨cell2005, cell2005_ok⟩, ⟨cell2006, cell2006_ok⟩, ⟨cell2007, cell2007_ok⟩, ⟨cell2008, cell2008_ok⟩, ⟨cell2009, cell2009_ok⟩, ⟨cell2010, cell2010_ok⟩, ⟨cell2011, cell2011_ok⟩, ⟨cell2012, cell2012_ok⟩, ⟨cell2013, cell2013_ok⟩, ⟨cell2014, cell2014_ok⟩, ⟨cell2015, cell2015_ok⟩],
  #[⟨cell2016, cell2016_ok⟩, ⟨cell2017, cell2017_ok⟩, ⟨cell2018, cell2018_ok⟩, ⟨cell2019, cell2019_ok⟩, ⟨cell2020, cell2020_ok⟩, ⟨cell2021, cell2021_ok⟩, ⟨cell2022, cell2022_ok⟩, ⟨cell2023, cell2023_ok⟩, ⟨cell2024, cell2024_ok⟩, ⟨cell2025, cell2025_ok⟩, ⟨cell2026, cell2026_ok⟩, ⟨cell2027, cell2027_ok⟩],
  #[⟨cell2028, cell2028_ok⟩, ⟨cell2029, cell2029_ok⟩, ⟨cell2030, cell2030_ok⟩, ⟨cell2031, cell2031_ok⟩, ⟨cell2032, cell2032_ok⟩, ⟨cell2033, cell2033_ok⟩, ⟨cell2034, cell2034_ok⟩, ⟨cell2035, cell2035_ok⟩, ⟨cell2036, cell2036_ok⟩, ⟨cell2037, cell2037_ok⟩, ⟨cell2038, cell2038_ok⟩, ⟨cell2039, cell2039_ok⟩],
  #[⟨cell2040, cell2040_ok⟩, ⟨cell2041, cell2041_ok⟩, ⟨cell2042, cell2042_ok⟩, ⟨cell2043, cell2043_ok⟩, ⟨cell2044, cell2044_ok⟩, ⟨cell2045, cell2045_ok⟩, ⟨cell2046, cell2046_ok⟩, ⟨cell2047, cell2047_ok⟩, ⟨cell2048, cell2048_ok⟩, ⟨cell2049, cell2049_ok⟩, ⟨cell2050, cell2050_ok⟩, ⟨cell2051, cell2051_ok⟩],
  #[⟨cell2052, cell2052_ok⟩, ⟨cell2053, cell2053_ok⟩, ⟨cell2054, cell2054_ok⟩, ⟨cell2055, cell2055_ok⟩, ⟨cell2056, cell2056_ok⟩, ⟨cell2057, cell2057_ok⟩, ⟨cell2058, cell2058_ok⟩, ⟨cell2059, cell2059_ok⟩, ⟨cell2060, cell2060_ok⟩, ⟨cell2061, cell2061_ok⟩, ⟨cell2062, cell2062_ok⟩, ⟨cell2063, cell2063_ok⟩],
  #[⟨cell2064, cell2064_ok⟩, ⟨cell2065, cell2065_ok⟩, ⟨cell2066, cell2066_ok⟩, ⟨cell2067, cell2067_ok⟩, ⟨cell2068, cell2068_ok⟩, ⟨cell2069, cell2069_ok⟩, ⟨cell2070, cell2070_ok⟩, ⟨cell2071, cell2071_ok⟩, ⟨cell2072, cell2072_ok⟩, ⟨cell2073, cell2073_ok⟩, ⟨cell2074, cell2074_ok⟩, ⟨cell2075, cell2075_ok⟩],
  #[⟨cell2076, cell2076_ok⟩, ⟨cell2077, cell2077_ok⟩, ⟨cell2078, cell2078_ok⟩, ⟨cell2079, cell2079_ok⟩, ⟨cell2080, cell2080_ok⟩, ⟨cell2081, cell2081_ok⟩, ⟨cell2082, cell2082_ok⟩, ⟨cell2083, cell2083_ok⟩, ⟨cell2084, cell2084_ok⟩, ⟨cell2085, cell2085_ok⟩, ⟨cell2086, cell2086_ok⟩, ⟨cell2087, cell2087_ok⟩],
  #[⟨cell2088, cell2088_ok⟩, ⟨cell2089, cell2089_ok⟩, ⟨cell2090, cell2090_ok⟩, ⟨cell2091, cell2091_ok⟩, ⟨cell2092, cell2092_ok⟩, ⟨cell2093, cell2093_ok⟩, ⟨cell2094, cell2094_ok⟩, ⟨cell2095, cell2095_ok⟩, ⟨cell2096, cell2096_ok⟩, ⟨cell2097, cell2097_ok⟩, ⟨cell2098, cell2098_ok⟩, ⟨cell2099, cell2099_ok⟩],
  #[⟨cell2100, cell2100_ok⟩, ⟨cell2101, cell2101_ok⟩, ⟨cell2102, cell2102_ok⟩, ⟨cell2103, cell2103_ok⟩, ⟨cell2104, cell2104_ok⟩, ⟨cell2105, cell2105_ok⟩, ⟨cell2106, cell2106_ok⟩, ⟨cell2107, cell2107_ok⟩, ⟨cell2108, cell2108_ok⟩, ⟨cell2109, cell2109_ok⟩, ⟨cell2110, cell2110_ok⟩, ⟨cell2111, cell2111_ok⟩],
  #[⟨cell2112, cell2112_ok⟩, ⟨cell2113, cell2113_ok⟩, ⟨cell2114, cell2114_ok⟩, ⟨cell2115, cell2115_ok⟩, ⟨cell2116, cell2116_ok⟩, ⟨cell2117, cell2117_ok⟩, ⟨cell2118, cell2118_ok⟩, ⟨cell2119, cell2119_ok⟩, ⟨cell2120, cell2120_ok⟩, ⟨cell2121, cell2121_ok⟩, ⟨cell2122, cell2122_ok⟩, ⟨cell2123, cell2123_ok⟩],
  #[⟨cell2124, cell2124_ok⟩, ⟨cell2125, cell2125_ok⟩, ⟨cell2126, cell2126_ok⟩, ⟨cell2127, cell2127_ok⟩, ⟨cell2128, cell2128_ok⟩, ⟨cell2129, cell2129_ok⟩, ⟨cell2130, cell2130_ok⟩, ⟨cell2131, cell2131_ok⟩, ⟨cell2132, cell2132_ok⟩, ⟨cell2133, cell2133_ok⟩, ⟨cell2134, cell2134_ok⟩, ⟨cell2135, cell2135_ok⟩],
  #[⟨cell2136, cell2136_ok⟩, ⟨cell2137, cell2137_ok⟩, ⟨cell2138, cell2138_ok⟩, ⟨cell2139, cell2139_ok⟩, ⟨cell2140, cell2140_ok⟩, ⟨cell2141, cell2141_ok⟩, ⟨cell2142, cell2142_ok⟩, ⟨cell2143, cell2143_ok⟩, ⟨cell2144, cell2144_ok⟩, ⟨cell2145, cell2145_ok⟩, ⟨cell2146, cell2146_ok⟩, ⟨cell2147, cell2147_ok⟩],
  #[⟨cell2148, cell2148_ok⟩, ⟨cell2149, cell2149_ok⟩, ⟨cell2150, cell2150_ok⟩, ⟨cell2151, cell2151_ok⟩, ⟨cell2152, cell2152_ok⟩, ⟨cell2153, cell2153_ok⟩, ⟨cell2154, cell2154_ok⟩, ⟨cell2155, cell2155_ok⟩, ⟨cell2156, cell2156_ok⟩, ⟨cell2157, cell2157_ok⟩, ⟨cell2158, cell2158_ok⟩, ⟨cell2159, cell2159_ok⟩],
  #[⟨cell2160, cell2160_ok⟩, ⟨cell2161, cell2161_ok⟩, ⟨cell2162, cell2162_ok⟩, ⟨cell2163, cell2163_ok⟩, ⟨cell2164, cell2164_ok⟩, ⟨cell2165, cell2165_ok⟩, ⟨cell2166, cell2166_ok⟩, ⟨cell2167, cell2167_ok⟩, ⟨cell2168, cell2168_ok⟩, ⟨cell2169, cell2169_ok⟩, ⟨cell2170, cell2170_ok⟩, ⟨cell2171, cell2171_ok⟩],
  #[⟨cell2172, cell2172_ok⟩, ⟨cell2173, cell2173_ok⟩, ⟨cell2174, cell2174_ok⟩, ⟨cell2175, cell2175_ok⟩, ⟨cell2176, cell2176_ok⟩, ⟨cell2177, cell2177_ok⟩, ⟨cell2178, cell2178_ok⟩, ⟨cell2179, cell2179_ok⟩, ⟨cell2180, cell2180_ok⟩, ⟨cell2181, cell2181_ok⟩, ⟨cell2182, cell2182_ok⟩, ⟨cell2183, cell2183_ok⟩],
  #[⟨cell2184, cell2184_ok⟩, ⟨cell2185, cell2185_ok⟩, ⟨cell2186, cell2186_ok⟩, ⟨cell2187, cell2187_ok⟩, ⟨cell2188, cell2188_ok⟩, ⟨cell2189, cell2189_ok⟩, ⟨cell2190, cell2190_ok⟩, ⟨cell2191, cell2191_ok⟩, ⟨cell2192, cell2192_ok⟩, ⟨cell2193, cell2193_ok⟩, ⟨cell2194, cell2194_ok⟩, ⟨cell2195, cell2195_ok⟩],
  #[⟨cell2196, cell2196_ok⟩, ⟨cell2197, cell2197_ok⟩, ⟨cell2198, cell2198_ok⟩, ⟨cell2199, cell2199_ok⟩, ⟨cell2200, cell2200_ok⟩, ⟨cell2201, cell2201_ok⟩, ⟨cell2202, cell2202_ok⟩, ⟨cell2203, cell2203_ok⟩, ⟨cell2204, cell2204_ok⟩, ⟨cell2205, cell2205_ok⟩, ⟨cell2206, cell2206_ok⟩, ⟨cell2207, cell2207_ok⟩],
  #[⟨cell2208, cell2208_ok⟩, ⟨cell2209, cell2209_ok⟩, ⟨cell2210, cell2210_ok⟩, ⟨cell2211, cell2211_ok⟩, ⟨cell2212, cell2212_ok⟩, ⟨cell2213, cell2213_ok⟩, ⟨cell2214, cell2214_ok⟩, ⟨cell2215, cell2215_ok⟩, ⟨cell2216, cell2216_ok⟩, ⟨cell2217, cell2217_ok⟩, ⟨cell2218, cell2218_ok⟩, ⟨cell2219, cell2219_ok⟩],
  #[⟨cell2220, cell2220_ok⟩, ⟨cell2221, cell2221_ok⟩, ⟨cell2222, cell2222_ok⟩, ⟨cell2223, cell2223_ok⟩, ⟨cell2224, cell2224_ok⟩, ⟨cell2225, cell2225_ok⟩, ⟨cell2226, cell2226_ok⟩, ⟨cell2227, cell2227_ok⟩, ⟨cell2228, cell2228_ok⟩, ⟨cell2229, cell2229_ok⟩, ⟨cell2230, cell2230_ok⟩, ⟨cell2231, cell2231_ok⟩],
  #[⟨cell2232, cell2232_ok⟩, ⟨cell2233, cell2233_ok⟩, ⟨cell2234, cell2234_ok⟩, ⟨cell2235, cell2235_ok⟩, ⟨cell2236, cell2236_ok⟩, ⟨cell2237, cell2237_ok⟩, ⟨cell2238, cell2238_ok⟩, ⟨cell2239, cell2239_ok⟩, ⟨cell2240, cell2240_ok⟩, ⟨cell2241, cell2241_ok⟩, ⟨cell2242, cell2242_ok⟩, ⟨cell2243, cell2243_ok⟩],
  #[⟨cell2244, cell2244_ok⟩, ⟨cell2245, cell2245_ok⟩, ⟨cell2246, cell2246_ok⟩, ⟨cell2247, cell2247_ok⟩, ⟨cell2248, cell2248_ok⟩, ⟨cell2249, cell2249_ok⟩, ⟨cell2250, cell2250_ok⟩, ⟨cell2251, cell2251_ok⟩, ⟨cell2252, cell2252_ok⟩, ⟨cell2253, cell2253_ok⟩, ⟨cell2254, cell2254_ok⟩, ⟨cell2255, cell2255_ok⟩],
  #[⟨cell2256, cell2256_ok⟩, ⟨cell2257, cell2257_ok⟩, ⟨cell2258, cell2258_ok⟩, ⟨cell2259, cell2259_ok⟩, ⟨cell2260, cell2260_ok⟩, ⟨cell2261, cell2261_ok⟩, ⟨cell2262, cell2262_ok⟩, ⟨cell2263, cell2263_ok⟩, ⟨cell2264, cell2264_ok⟩, ⟨cell2265, cell2265_ok⟩, ⟨cell2266, cell2266_ok⟩, ⟨cell2267, cell2267_ok⟩],
  #[⟨cell2268, cell2268_ok⟩, ⟨cell2269, cell2269_ok⟩, ⟨cell2270, cell2270_ok⟩, ⟨cell2271, cell2271_ok⟩, ⟨cell2272, cell2272_ok⟩, ⟨cell2273, cell2273_ok⟩, ⟨cell2274, cell2274_ok⟩, ⟨cell2275, cell2275_ok⟩, ⟨cell2276, cell2276_ok⟩, ⟨cell2277, cell2277_ok⟩, ⟨cell2278, cell2278_ok⟩, ⟨cell2279, cell2279_ok⟩],
  #[⟨cell2280, cell2280_ok⟩, ⟨cell2281, cell2281_ok⟩, ⟨cell2282, cell2282_ok⟩, ⟨cell2283, cell2283_ok⟩, ⟨cell2284, cell2284_ok⟩, ⟨cell2285, cell2285_ok⟩, ⟨cell2286, cell2286_ok⟩, ⟨cell2287, cell2287_ok⟩, ⟨cell2288, cell2288_ok⟩, ⟨cell2289, cell2289_ok⟩, ⟨cell2290, cell2290_ok⟩, ⟨cell2291, cell2291_ok⟩],
  #[⟨cell2292, cell2292_ok⟩, ⟨cell2293, cell2293_ok⟩, ⟨cell2294, cell2294_ok⟩, ⟨cell2295, cell2295_ok⟩, ⟨cell2296, cell2296_ok⟩, ⟨cell2297, cell2297_ok⟩, ⟨cell2298, cell2298_ok⟩, ⟨cell2299, cell2299_ok⟩, ⟨cell2300, cell2300_ok⟩, ⟨cell2301, cell2301_ok⟩, ⟨cell2302, cell2302_ok⟩, ⟨cell2303, cell2303_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-1920
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell1920, cell1920_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok1920 : checkRange 1920 agrees 32 = true := by decide +kernel

private theorem ok1952 : checkRange 1952 agrees 32 = true := by decide +kernel

private theorem ok1984 : checkRange 1984 agrees 32 = true := by decide +kernel

private theorem ok2016 : checkRange 2016 agrees 32 = true := by decide +kernel

private theorem ok2048 : checkRange 2048 agrees 32 = true := by decide +kernel

private theorem ok2080 : checkRange 2080 agrees 32 = true := by decide +kernel

private theorem ok2112 : checkRange 2112 agrees 32 = true := by decide +kernel

private theorem ok2144 : checkRange 2144 agrees 32 = true := by decide +kernel

private theorem ok2176 : checkRange 2176 agrees 32 = true := by decide +kernel

private theorem ok2208 : checkRange 2208 agrees 32 = true := by decide +kernel

private theorem ok2240 : checkRange 2240 agrees 32 = true := by decide +kernel

private theorem ok2272 : checkRange 2272 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 1920 agrees 384 = true :=
  (checked_append 1920 agrees 192 192
    (checked_append 1920 agrees 96 96
    (checked_append 1920 agrees 32 64
    ok1920 (checked_append 1952 agrees 32 32
    ok1952 ok1984)) (checked_append 2016 agrees 32 64
    ok2016 (checked_append 2048 agrees 32 32
    ok2048 ok2080))) (checked_append 2112 agrees 96 96
    (checked_append 2112 agrees 32 64
    ok2112 (checked_append 2144 agrees 32 32
    ok2144 ok2176)) (checked_append 2208 agrees 32 64
    ok2208 (checked_append 2240 agrees 32 32
    ok2240 ok2272))))

theorem supply (j : Nat) (hlo : 1920 ≤ j) (hhi : j < 2304) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 1920 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From1920
end QatlibOpenQuestions.MUB6.TaoRefined
