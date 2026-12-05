module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles24_1920_2304

def cell1920 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 16, 19], ![12, 132, 300, 396, 468], 13089970/10^8, 141822547/10^8⟩
theorem cell1920_ok : cell1920.linearCheck = true ∨ cell1920.check = true :=
  Or.inl (by decide +kernel)

def cell1921 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 16, 20], ![12, 132, 300, 396, 492], 13089970/10^8, 153855230/10^8⟩
theorem cell1921_ok : cell1921.linearCheck = true ∨ cell1921.check = true :=
  Or.inl (by decide +kernel)

def cell1922 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 16, 21], ![12, 132, 300, 396, 516], 13089970/10^8, 163345605/10^8⟩
theorem cell1922_ok : cell1922.linearCheck = true ∨ cell1922.check = true :=
  Or.inl (by decide +kernel)

def cell1923 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 16, 22], ![12, 132, 300, 396, 540], 13089970/10^8, 170116279/10^8⟩
theorem cell1923_ok : cell1923.linearCheck = true ∨ cell1923.check = true :=
  Or.inl (by decide +kernel)

def cell1924 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 16, 23], ![12, 132, 300, 396, 564], 13089970/10^8, 174042682/10^8⟩
theorem cell1924_ok : cell1924.linearCheck = true ∨ cell1924.check = true :=
  Or.inl (by decide +kernel)

def cell1925 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 17, 17], ![12, 132, 300, 420, 420], 13089970/10^8, 131869164/10^8⟩
theorem cell1925_ok : cell1925.linearCheck = true ∨ cell1925.check = true :=
  Or.inl (by decide +kernel)

def cell1926 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 17, 18], ![12, 132, 300, 420, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell1926_ok : cell1926.linearCheck = true ∨ cell1926.check = true :=
  Or.inl (by decide +kernel)

def cell1927 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 17, 19], ![12, 132, 300, 420, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell1927_ok : cell1927.linearCheck = true ∨ cell1927.check = true :=
  Or.inl (by decide +kernel)

def cell1928 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 17, 20], ![12, 132, 300, 420, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell1928_ok : cell1928.linearCheck = true ∨ cell1928.check = true :=
  Or.inl (by decide +kernel)

def cell1929 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 17, 21], ![12, 132, 300, 420, 516], 13089970/10^8, 189386026/10^8⟩
theorem cell1929_ok : cell1929.linearCheck = true ∨ cell1929.check = true :=
  Or.inr (by decide +kernel)

def cell1930 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 17, 22], ![12, 132, 300, 420, 540], 13089970/10^8, 196157056/10^8⟩
theorem cell1930_ok : cell1930.linearCheck = true ∨ cell1930.check = true :=
  Or.inr (by decide +kernel)

def cell1931 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 17, 23], ![12, 132, 300, 420, 564], 13089970/10^8, 199571785/10^8⟩
theorem cell1931_ok : cell1931.linearCheck = true ∨ cell1931.check = true :=
  Or.inr (by decide +kernel)

def cell1932 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 18, 18], ![12, 132, 300, 444, 444], 13089970/10^8, 170864093/10^8⟩
theorem cell1932_ok : cell1932.linearCheck = true ∨ cell1932.check = true :=
  Or.inl (by decide +kernel)

def cell1933 : QuadraticCell :=
  ⟨24, ![0, 5, 12, 18, 19], ![12, 132, 300, 444, 468], 13089970/10^8, 188558236/10^8⟩
theorem cell1933_ok : cell1933.linearCheck = true ∨ cell1933.check = true :=
  Or.inr (by decide +kernel)

def cell1934 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 14, 20], ![12, 132, 324, 348, 492], 13089970/10^8, 121100012/10^8⟩
theorem cell1934_ok : cell1934.linearCheck = true ∨ cell1934.check = true :=
  Or.inl (by decide +kernel)

def cell1935 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 14, 21], ![12, 132, 324, 348, 516], 13089970/10^8, 129001250/10^8⟩
theorem cell1935_ok : cell1935.linearCheck = true ∨ cell1935.check = true :=
  Or.inl (by decide +kernel)

def cell1936 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 14, 22], ![12, 132, 324, 348, 540], 13089970/10^8, 135233439/10^8⟩
theorem cell1936_ok : cell1936.linearCheck = true ∨ cell1936.check = true :=
  Or.inl (by decide +kernel)

def cell1937 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 14, 23], ![12, 132, 324, 348, 564], 13089970/10^8, 139618305/10^8⟩
theorem cell1937_ok : cell1937.linearCheck = true ∨ cell1937.check = true :=
  Or.inl (by decide +kernel)

def cell1938 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 15, 20], ![12, 132, 324, 372, 492], 13089970/10^8, 146749527/10^8⟩
theorem cell1938_ok : cell1938.linearCheck = true ∨ cell1938.check = true :=
  Or.inl (by decide +kernel)

def cell1939 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 15, 21], ![12, 132, 324, 372, 516], 13089970/10^8, 153334709/10^8⟩
theorem cell1939_ok : cell1939.linearCheck = true ∨ cell1939.check = true :=
  Or.inl (by decide +kernel)

def cell1940 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 15, 22], ![12, 132, 324, 372, 540], 13089970/10^8, 157497720/10^8⟩
theorem cell1940_ok : cell1940.linearCheck = true ∨ cell1940.check = true :=
  Or.inl (by decide +kernel)

def cell1941 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 15, 23], ![12, 132, 324, 372, 564], 13089970/10^8, 159151614/10^8⟩
theorem cell1941_ok : cell1941.linearCheck = true ∨ cell1941.check = true :=
  Or.inl (by decide +kernel)

def cell1942 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 16, 16], ![12, 132, 324, 396, 396], 13089970/10^8, 118994100/10^8⟩
theorem cell1942_ok : cell1942.linearCheck = true ∨ cell1942.check = true :=
  Or.inl (by decide +kernel)

def cell1943 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 16, 17], ![12, 132, 324, 396, 420], 13089970/10^8, 136092825/10^8⟩
theorem cell1943_ok : cell1943.linearCheck = true ∨ cell1943.check = true :=
  Or.inl (by decide +kernel)

def cell1944 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 16, 18], ![12, 132, 324, 396, 444], 13089970/10^8, 150925616/10^8⟩
theorem cell1944_ok : cell1944.linearCheck = true ∨ cell1944.check = true :=
  Or.inl (by decide +kernel)

def cell1945 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 16, 19], ![12, 132, 324, 396, 468], 13089970/10^8, 163221697/10^8⟩
theorem cell1945_ok : cell1945.linearCheck = true ∨ cell1945.check = true :=
  Or.inl (by decide +kernel)

def cell1946 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 16, 20], ![12, 132, 324, 396, 492], 13089970/10^8, 172760984/10^8⟩
theorem cell1946_ok : cell1946.linearCheck = true ∨ cell1946.check = true :=
  Or.inl (by decide +kernel)

def cell1947 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 16, 21], ![12, 132, 324, 396, 516], 13089970/10^8, 179374549/10^8⟩
theorem cell1947_ok : cell1947.linearCheck = true ∨ cell1947.check = true :=
  Or.inl (by decide +kernel)

def cell1948 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 16, 22], ![12, 132, 324, 396, 540], 13089970/10^8, 182945969/10^8⟩
theorem cell1948_ok : cell1948.linearCheck = true ∨ cell1948.check = true :=
  Or.inr (by decide +kernel)

def cell1949 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 16, 23], ![12, 132, 324, 396, 564], 13089970/10^8, 183412568/10^8⟩
theorem cell1949_ok : cell1949.linearCheck = true ∨ cell1949.check = true :=
  Or.inr (by decide +kernel)

def cell1950 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 17, 17], ![12, 132, 324, 420, 420], 13089970/10^8, 155710904/10^8⟩
theorem cell1950_ok : cell1950.linearCheck = true ∨ cell1950.check = true :=
  Or.inl (by decide +kernel)

def cell1951 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 17, 18], ![12, 132, 324, 420, 444], 13089970/10^8, 172683800/10^8⟩
theorem cell1951_ok : cell1951.linearCheck = true ∨ cell1951.check = true :=
  Or.inl (by decide +kernel)

def cell1952 : QuadraticCell :=
  ⟨24, ![0, 5, 13, 17, 19], ![12, 132, 324, 420, 468], 13089970/10^8, 186715933/10^8⟩
theorem cell1952_ok : cell1952.linearCheck = true ∨ cell1952.check = true :=
  Or.inr (by decide +kernel)

def cell1953 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 14, 16], ![12, 132, 348, 348, 396], 13089970/10^8, 103078669/10^8⟩
theorem cell1953_ok : cell1953.linearCheck = true ∨ cell1953.check = true :=
  Or.inl (by decide +kernel)

def cell1954 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 14, 17], ![12, 132, 348, 348, 420], 13089970/10^8, 115990291/10^8⟩
theorem cell1954_ok : cell1954.linearCheck = true ∨ cell1954.check = true :=
  Or.inl (by decide +kernel)

def cell1955 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 14, 18], ![12, 132, 348, 348, 444], 13089970/10^8, 127469167/10^8⟩
theorem cell1955_ok : cell1955.linearCheck = true ∨ cell1955.check = true :=
  Or.inl (by decide +kernel)

def cell1956 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 14, 19], ![12, 132, 348, 348, 468], 13089970/10^8, 137181210/10^8⟩
theorem cell1956_ok : cell1956.linearCheck = true ∨ cell1956.check = true :=
  Or.inl (by decide +kernel)

def cell1957 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 14, 20], ![12, 132, 348, 348, 492], 13089970/10^8, 144877445/10^8⟩
theorem cell1957_ok : cell1957.linearCheck = true ∨ cell1957.check = true :=
  Or.inl (by decide +kernel)

def cell1958 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 14, 21], ![12, 132, 348, 348, 516], 13089970/10^8, 150375602/10^8⟩
theorem cell1958_ok : cell1958.linearCheck = true ∨ cell1958.check = true :=
  Or.inl (by decide +kernel)

def cell1959 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 14, 22], ![12, 132, 348, 348, 540], 13089970/10^8, 153551616/10^8⟩
theorem cell1959_ok : cell1959.linearCheck = true ∨ cell1959.check = true :=
  Or.inl (by decide +kernel)

def cell1960 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 14, 23], ![12, 132, 348, 348, 564], 13089970/10^8, 154335749/10^8⟩
theorem cell1960_ok : cell1960.linearCheck = true ∨ cell1960.check = true :=
  Or.inl (by decide +kernel)

def cell1961 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 15, 16], ![12, 132, 348, 372, 396], 13089970/10^8, 125034296/10^8⟩
theorem cell1961_ok : cell1961.linearCheck = true ∨ cell1961.check = true :=
  Or.inl (by decide +kernel)

def cell1962 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 15, 17], ![12, 132, 348, 372, 420], 13089970/10^8, 140151614/10^8⟩
theorem cell1962_ok : cell1962.linearCheck = true ∨ cell1962.check = true :=
  Or.inl (by decide +kernel)

def cell1963 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 15, 18], ![12, 132, 348, 372, 444], 13089970/10^8, 152973458/10^8⟩
theorem cell1963_ok : cell1963.linearCheck = true ∨ cell1963.check = true :=
  Or.inl (by decide +kernel)

def cell1964 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 15, 19], ![12, 132, 348, 372, 468], 13089970/10^8, 163256418/10^8⟩
theorem cell1964_ok : cell1964.linearCheck = true ∨ cell1964.check = true :=
  Or.inl (by decide +kernel)

def cell1965 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 15, 20], ![12, 132, 348, 372, 492], 13089970/10^8, 170810450/10^8⟩
theorem cell1965_ok : cell1965.linearCheck = true ∨ cell1965.check = true :=
  Or.inl (by decide +kernel)

def cell1966 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 15, 21], ![12, 132, 348, 372, 516], 13089970/10^8, 175498027/10^8⟩
theorem cell1966_ok : cell1966.linearCheck = true ∨ cell1966.check = true :=
  Or.inl (by decide +kernel)

def cell1967 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 15, 22], ![12, 132, 348, 372, 540], 13089970/10^8, 177234513/10^8⟩
theorem cell1967_ok : cell1967.linearCheck = true ∨ cell1967.check = true :=
  Or.inl (by decide +kernel)

def cell1968 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 15, 23], ![12, 132, 348, 372, 564], 13089970/10^8, 175988675/10^8⟩
theorem cell1968_ok : cell1968.linearCheck = true ∨ cell1968.check = true :=
  Or.inl (by decide +kernel)

def cell1969 : QuadraticCell :=
  ⟨24, ![0, 5, 14, 16, 18], ![12, 132, 348, 396, 444], 13089970/10^8, 176768012/10^8⟩
theorem cell1969_ok : cell1969.linearCheck = true ∨ cell1969.check = true :=
  Or.inl (by decide +kernel)

def cell1970 : QuadraticCell :=
  ⟨24, ![0, 5, 15, 15, 16], ![12, 132, 372, 372, 396], 13089970/10^8, 148340505/10^8⟩
theorem cell1970_ok : cell1970.linearCheck = true ∨ cell1970.check = true :=
  Or.inl (by decide +kernel)

def cell1971 : QuadraticCell :=
  ⟨24, ![0, 5, 15, 15, 17], ![12, 132, 372, 372, 420], 13089970/10^8, 164906546/10^8⟩
theorem cell1971_ok : cell1971.linearCheck = true ∨ cell1971.check = true :=
  Or.inl (by decide +kernel)

def cell1972 : QuadraticCell :=
  ⟨24, ![0, 5, 15, 15, 18], ![12, 132, 372, 372, 444], 13089970/10^8, 178651437/10^8⟩
theorem cell1972_ok : cell1972.linearCheck = true ∨ cell1972.check = true :=
  Or.inl (by decide +kernel)

def cell1973 : QuadraticCell :=
  ⟨24, ![0, 5, 15, 20, 21], ![12, 132, 372, 492, 516], 13089970/10^8, 310668831/10^8⟩
theorem cell1973_ok : cell1973.linearCheck = true ∨ cell1973.check = true :=
  Or.inl (by decide +kernel)

def cell1974 : QuadraticCell :=
  ⟨24, ![0, 5, 15, 21, 21], ![12, 132, 372, 516, 516], 13089970/10^8, 322484627/10^8⟩
theorem cell1974_ok : cell1974.linearCheck = true ∨ cell1974.check = true :=
  Or.inl (by decide +kernel)

def cell1975 : QuadraticCell :=
  ⟨24, ![0, 5, 16, 19, 20], ![12, 132, 396, 468, 492], 13089970/10^8, 312485045/10^8⟩
theorem cell1975_ok : cell1975.linearCheck = true ∨ cell1975.check = true :=
  Or.inl (by decide +kernel)

def cell1976 : QuadraticCell :=
  ⟨24, ![0, 5, 16, 19, 21], ![12, 132, 396, 468, 516], 13089970/10^8, 320626551/10^8⟩
theorem cell1976_ok : cell1976.linearCheck = true ∨ cell1976.check = true :=
  Or.inl (by decide +kernel)

def cell1977 : QuadraticCell :=
  ⟨24, ![0, 5, 16, 19, 22], ![12, 132, 396, 468, 540], 13089970/10^8, 324128288/10^8⟩
theorem cell1977_ok : cell1977.linearCheck = true ∨ cell1977.check = true :=
  Or.inl (by decide +kernel)

def cell1978 : QuadraticCell :=
  ⟨24, ![0, 5, 16, 20, 20], ![12, 132, 396, 492, 492], 13089970/10^8, 326664665/10^8⟩
theorem cell1978_ok : cell1978.linearCheck = true ∨ cell1978.check = true :=
  Or.inl (by decide +kernel)

def cell1979 : QuadraticCell :=
  ⟨24, ![0, 5, 16, 20, 21], ![12, 132, 396, 492, 516], 13089970/10^8, 336423557/10^8⟩
theorem cell1979_ok : cell1979.linearCheck = true ∨ cell1979.check = true :=
  Or.inl (by decide +kernel)

def cell1980 : QuadraticCell :=
  ⟨24, ![0, 5, 16, 20, 22], ![12, 132, 396, 492, 540], 13089970/10^8, 341495148/10^8⟩
theorem cell1980_ok : cell1980.linearCheck = true ∨ cell1980.check = true :=
  Or.inl (by decide +kernel)

def cell1981 : QuadraticCell :=
  ⟨24, ![0, 5, 16, 21, 21], ![12, 132, 396, 516, 516], 13089970/10^8, 347871792/10^8⟩
theorem cell1981_ok : cell1981.linearCheck = true ∨ cell1981.check = true :=
  Or.inl (by decide +kernel)

def cell1982 : QuadraticCell :=
  ⟨24, ![0, 5, 16, 21, 22], ![12, 132, 396, 516, 540], 13089970/10^8, 354639866/10^8⟩
theorem cell1982_ok : cell1982.linearCheck = true ∨ cell1982.check = true :=
  Or.inl (by decide +kernel)

def cell1983 : QuadraticCell :=
  ⟨24, ![0, 5, 17, 18, 20], ![12, 132, 420, 444, 492], 13089970/10^8, 319272858/10^8⟩
theorem cell1983_ok : cell1983.linearCheck = true ∨ cell1983.check = true :=
  Or.inl (by decide +kernel)

def cell1984 : QuadraticCell :=
  ⟨24, ![0, 5, 17, 18, 21], ![12, 132, 420, 444, 516], 13089970/10^8, 326482403/10^8⟩
theorem cell1984_ok : cell1984.linearCheck = true ∨ cell1984.check = true :=
  Or.inl (by decide +kernel)

def cell1985 : QuadraticCell :=
  ⟨24, ![0, 5, 17, 18, 22], ![12, 132, 420, 444, 540], 13089970/10^8, 328994711/10^8⟩
theorem cell1985_ok : cell1985.linearCheck = true ∨ cell1985.check = true :=
  Or.inl (by decide +kernel)

def cell1986 : QuadraticCell :=
  ⟨24, ![0, 5, 17, 19, 20], ![12, 132, 420, 468, 492], 13089970/10^8, 337864902/10^8⟩
theorem cell1986_ok : cell1986.linearCheck = true ∨ cell1986.check = true :=
  Or.inl (by decide +kernel)

def cell1987 : QuadraticCell :=
  ⟨24, ![0, 5, 17, 19, 21], ![12, 132, 420, 468, 516], 13089970/10^8, 346393789/10^8⟩
theorem cell1987_ok : cell1987.linearCheck = true ∨ cell1987.check = true :=
  Or.inl (by decide +kernel)

def cell1988 : QuadraticCell :=
  ⟨24, ![0, 5, 17, 19, 22], ![12, 132, 420, 468, 540], 13089970/10^8, 350141658/10^8⟩
theorem cell1988_ok : cell1988.linearCheck = true ∨ cell1988.check = true :=
  Or.inl (by decide +kernel)

def cell1989 : QuadraticCell :=
  ⟨24, ![0, 5, 17, 20, 20], ![12, 132, 420, 492, 492], 13089970/10^8, 352390912/10^8⟩
theorem cell1989_ok : cell1989.linearCheck = true ∨ cell1989.check = true :=
  Or.inl (by decide +kernel)

def cell1990 : QuadraticCell :=
  ⟨24, ![0, 5, 17, 20, 21], ![12, 132, 420, 492, 516], 13089970/10^8, 362397358/10^8⟩
theorem cell1990_ok : cell1990.linearCheck = true ∨ cell1990.check = true :=
  Or.inl (by decide +kernel)

def cell1991 : QuadraticCell :=
  ⟨24, ![0, 5, 17, 20, 22], ![12, 132, 420, 492, 540], 13089970/10^8, 367590442/10^8⟩
theorem cell1991_ok : cell1991.linearCheck = true ∨ cell1991.check = true :=
  Or.inl (by decide +kernel)

def cell1992 : QuadraticCell :=
  ⟨24, ![0, 5, 17, 21, 21], ![12, 132, 420, 516, 516], 13089970/10^8, 373961632/10^8⟩
theorem cell1992_ok : cell1992.linearCheck = true ∨ cell1992.check = true :=
  Or.inl (by decide +kernel)

def cell1993 : QuadraticCell :=
  ⟨24, ![0, 5, 17, 21, 22], ![12, 132, 420, 516, 540], 13089970/10^8, 380729189/10^8⟩
theorem cell1993_ok : cell1993.linearCheck = true ∨ cell1993.check = true :=
  Or.inl (by decide +kernel)

def cell1994 : QuadraticCell :=
  ⟨24, ![0, 5, 18, 18, 20], ![12, 132, 444, 444, 492], 13089970/10^8, 341868287/10^8⟩
theorem cell1994_ok : cell1994.linearCheck = true ∨ cell1994.check = true :=
  Or.inl (by decide +kernel)

def cell1995 : QuadraticCell :=
  ⟨24, ![0, 5, 18, 18, 21], ![12, 132, 444, 444, 516], 13089970/10^8, 349990414/10^8⟩
theorem cell1995_ok : cell1995.linearCheck = true ∨ cell1995.check = true :=
  Or.inl (by decide +kernel)

def cell1996 : QuadraticCell :=
  ⟨24, ![0, 5, 18, 19, 20], ![12, 132, 444, 468, 492], 13089970/10^8, 361120457/10^8⟩
theorem cell1996_ok : cell1996.linearCheck = true ∨ cell1996.check = true :=
  Or.inl (by decide +kernel)

def cell1997 : QuadraticCell :=
  ⟨24, ![0, 5, 18, 19, 21], ![12, 132, 444, 468, 516], 13089970/10^8, 370415595/10^8⟩
theorem cell1997_ok : cell1997.linearCheck = true ∨ cell1997.check = true :=
  Or.inl (by decide +kernel)

def cell1998 : QuadraticCell :=
  ⟨24, ![0, 5, 19, 19, 20], ![12, 132, 468, 468, 492], 13089970/10^8, 381188944/10^8⟩
theorem cell1998_ok : cell1998.linearCheck = true ∨ cell1998.check = true :=
  Or.inl (by decide +kernel)

def cell1999 : QuadraticCell :=
  ⟨24, ![0, 5, 19, 19, 21], ![12, 132, 468, 468, 516], 13089970/10^8, 391516415/10^8⟩
theorem cell1999_ok : cell1999.linearCheck = true ∨ cell1999.check = true :=
  Or.inl (by decide +kernel)

def cell2000 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 6, 10], ![12, 156, 156, 156, 252], 13089970/10^8, 355245305/10^8⟩
theorem cell2000_ok : cell2000.linearCheck = true ∨ cell2000.check = true :=
  Or.inl (by decide +kernel)

def cell2001 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 6, 11], ![12, 156, 156, 156, 276], 13089970/10^8, 329209742/10^8⟩
theorem cell2001_ok : cell2001.linearCheck = true ∨ cell2001.check = true :=
  Or.inl (by decide +kernel)

def cell2002 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 6, 12], ![12, 156, 156, 156, 300], 13089970/10^8, 303592537/10^8⟩
theorem cell2002_ok : cell2002.linearCheck = true ∨ cell2002.check = true :=
  Or.inr (by decide +kernel)

def cell2003 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 7, 10], ![12, 156, 156, 180, 252], 13089970/10^8, 344614088/10^8⟩
theorem cell2003_ok : cell2003.linearCheck = true ∨ cell2003.check = true :=
  Or.inl (by decide +kernel)

def cell2004 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 7, 11], ![12, 156, 156, 180, 276], 13089970/10^8, 318779204/10^8⟩
theorem cell2004_ok : cell2004.linearCheck = true ∨ cell2004.check = true :=
  Or.inl (by decide +kernel)

def cell2005 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 8, 8], ![12, 156, 156, 204, 204], 13089970/10^8, 373549762/10^8⟩
theorem cell2005_ok : cell2005.linearCheck = true ∨ cell2005.check = true :=
  Or.inl (by decide +kernel)

def cell2006 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 8, 9], ![12, 156, 156, 204, 228], 13089970/10^8, 353082459/10^8⟩
theorem cell2006_ok : cell2006.linearCheck = true ∨ cell2006.check = true :=
  Or.inl (by decide +kernel)

def cell2007 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 8, 10], ![12, 156, 156, 204, 252], 13089970/10^8, 329539142/10^8⟩
theorem cell2007_ok : cell2007.linearCheck = true ∨ cell2007.check = true :=
  Or.inl (by decide +kernel)

def cell2008 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 8, 11], ![12, 156, 156, 204, 276], 13089970/10^8, 304008422/10^8⟩
theorem cell2008_ok : cell2008.linearCheck = true ∨ cell2008.check = true :=
  Or.inr (by decide +kernel)

def cell2009 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 9, 9], ![12, 156, 156, 228, 228], 13089970/10^8, 333403640/10^8⟩
theorem cell2009_ok : cell2009.linearCheck = true ∨ cell2009.check = true :=
  Or.inl (by decide +kernel)

def cell2010 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 9, 10], ![12, 156, 156, 228, 252], 13089970/10^8, 310488866/10^8⟩
theorem cell2010_ok : cell2010.linearCheck = true ∨ cell2010.check = true :=
  Or.inl (by decide +kernel)

def cell2011 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 9, 15], ![12, 156, 156, 228, 372], 13089970/10^8, 195656032/10^8⟩
theorem cell2011_ok : cell2011.linearCheck = true ∨ cell2011.check = true :=
  Or.inr (by decide +kernel)

def cell2012 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 10, 14], ![12, 156, 156, 252, 348], 13089970/10^8, 188738379/10^8⟩
theorem cell2012_ok : cell2012.linearCheck = true ∨ cell2012.check = true :=
  Or.inr (by decide +kernel)

def cell2013 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 10, 15], ![12, 156, 156, 252, 372], 13089970/10^8, 171419066/10^8⟩
theorem cell2013_ok : cell2013.linearCheck = true ∨ cell2013.check = true :=
  Or.inl (by decide +kernel)

def cell2014 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 11, 13], ![12, 156, 156, 276, 324], 13089970/10^8, 187042339/10^8⟩
theorem cell2014_ok : cell2014.linearCheck = true ∨ cell2014.check = true :=
  Or.inr (by decide +kernel)

def cell2015 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 11, 14], ![12, 156, 156, 276, 348], 13089970/10^8, 163608552/10^8⟩
theorem cell2015_ok : cell2015.linearCheck = true ∨ cell2015.check = true :=
  Or.inl (by decide +kernel)

def cell2016 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 11, 15], ![12, 156, 156, 276, 372], 13089970/10^8, 145641897/10^8⟩
theorem cell2016_ok : cell2016.linearCheck = true ∨ cell2016.check = true :=
  Or.inl (by decide +kernel)

def cell2017 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 12, 20], ![12, 156, 156, 300, 492], 13089970/10^8, 179758630/10^8⟩
theorem cell2017_ok : cell2017.linearCheck = true ∨ cell2017.check = true :=
  Or.inr (by decide +kernel)

def cell2018 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 13, 20], ![12, 156, 156, 324, 492], 13089970/10^8, 169755154/10^8⟩
theorem cell2018_ok : cell2018.linearCheck = true ∨ cell2018.check = true :=
  Or.inl (by decide +kernel)

def cell2019 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 14, 20], ![12, 156, 156, 348, 492], 13089970/10^8, 170160181/10^8⟩
theorem cell2019_ok : cell2019.linearCheck = true ∨ cell2019.check = true :=
  Or.inl (by decide +kernel)

def cell2020 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 15, 20], ![12, 156, 156, 372, 492], 13089970/10^8, 180877881/10^8⟩
theorem cell2020_ok : cell2020.linearCheck = true ∨ cell2020.check = true :=
  Or.inr (by decide +kernel)

def cell2021 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 19, 22], ![12, 156, 156, 468, 540], 13089970/10^8, 314230967/10^8⟩
theorem cell2021_ok : cell2021.linearCheck = true ∨ cell2021.check = true :=
  Or.inl (by decide +kernel)

def cell2022 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 20, 21], ![12, 156, 156, 492, 516], 13089970/10^8, 321225015/10^8⟩
theorem cell2022_ok : cell2022.linearCheck = true ∨ cell2022.check = true :=
  Or.inl (by decide +kernel)

def cell2023 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 20, 22], ![12, 156, 156, 492, 540], 13089970/10^8, 339500617/10^8⟩
theorem cell2023_ok : cell2023.linearCheck = true ∨ cell2023.check = true :=
  Or.inl (by decide +kernel)

def cell2024 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 21, 21], ![12, 156, 156, 516, 516], 13089970/10^8, 343595274/10^8⟩
theorem cell2024_ok : cell2024.linearCheck = true ∨ cell2024.check = true :=
  Or.inl (by decide +kernel)

def cell2025 : QuadraticCell :=
  ⟨24, ![0, 6, 6, 21, 22], ![12, 156, 156, 516, 540], 13089970/10^8, 362559507/10^8⟩
theorem cell2025_ok : cell2025.linearCheck = true ∨ cell2025.check = true :=
  Or.inl (by decide +kernel)

def cell2026 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 7, 10], ![12, 156, 180, 180, 252], 13089970/10^8, 335680621/10^8⟩
theorem cell2026_ok : cell2026.linearCheck = true ∨ cell2026.check = true :=
  Or.inl (by decide +kernel)

def cell2027 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 7, 11], ![12, 156, 180, 180, 276], 13089970/10^8, 310200377/10^8⟩
theorem cell2027_ok : cell2027.linearCheck = true ∨ cell2027.check = true :=
  Or.inr (by decide +kernel)

def cell2028 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 8, 8], ![12, 156, 180, 204, 204], 13089970/10^8, 364190105/10^8⟩
theorem cell2028_ok : cell2028.linearCheck = true ∨ cell2028.check = true :=
  Or.inl (by decide +kernel)

def cell2029 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 8, 9], ![12, 156, 180, 204, 228], 13089970/10^8, 344880551/10^8⟩
theorem cell2029_ok : cell2029.linearCheck = true ∨ cell2029.check = true :=
  Or.inl (by decide +kernel)

def cell2030 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 8, 10], ![12, 156, 180, 204, 252], 13089970/10^8, 322234668/10^8⟩
theorem cell2030_ok : cell2030.linearCheck = true ∨ cell2030.check = true :=
  Or.inl (by decide +kernel)

def cell2031 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 9, 9], ![12, 156, 180, 228, 228], 13089970/10^8, 326517569/10^8⟩
theorem cell2031_ok : cell2031.linearCheck = true ∨ cell2031.check = true :=
  Or.inl (by decide +kernel)

def cell2032 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 9, 10], ![12, 156, 180, 228, 252], 13089970/10^8, 304668402/10^8⟩
theorem cell2032_ok : cell2032.linearCheck = true ∨ cell2032.check = true :=
  Or.inr (by decide +kernel)

def cell2033 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 9, 15], ![12, 156, 180, 228, 372], 13089970/10^8, 186281459/10^8⟩
theorem cell2033_ok : cell2033.linearCheck = true ∨ cell2033.check = true :=
  Or.inr (by decide +kernel)

def cell2034 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 10, 14], ![12, 156, 180, 252, 348], 13089970/10^8, 183539972/10^8⟩
theorem cell2034_ok : cell2034.linearCheck = true ∨ cell2034.check = true :=
  Or.inr (by decide +kernel)

def cell2035 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 10, 15], ![12, 156, 180, 252, 372], 13089970/10^8, 163608552/10^8⟩
theorem cell2035_ok : cell2035.linearCheck = true ∨ cell2035.check = true :=
  Or.inl (by decide +kernel)

def cell2036 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 11, 13], ![12, 156, 180, 276, 324], 13089970/10^8, 184618058/10^8⟩
theorem cell2036_ok : cell2036.linearCheck = true ∨ cell2036.check = true :=
  Or.inr (by decide +kernel)

def cell2037 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 11, 14], ![12, 156, 180, 276, 348], 13089970/10^8, 159730984/10^8⟩
theorem cell2037_ok : cell2037.linearCheck = true ∨ cell2037.check = true :=
  Or.inl (by decide +kernel)

def cell2038 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 11, 15], ![12, 156, 180, 276, 372], 13089970/10^8, 138839143/10^8⟩
theorem cell2038_ok : cell2038.linearCheck = true ∨ cell2038.check = true :=
  Or.inl (by decide +kernel)

def cell2039 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 12, 20], ![12, 156, 180, 300, 492], 13089970/10^8, 156813674/10^8⟩
theorem cell2039_ok : cell2039.linearCheck = true ∨ cell2039.check = true :=
  Or.inl (by decide +kernel)

def cell2040 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 12, 21], ![12, 156, 180, 300, 516], 13089970/10^8, 182917324/10^8⟩
theorem cell2040_ok : cell2040.linearCheck = true ∨ cell2040.check = true :=
  Or.inr (by decide +kernel)

def cell2041 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 13, 20], ![12, 156, 180, 324, 492], 13089970/10^8, 145238341/10^8⟩
theorem cell2041_ok : cell2041.linearCheck = true ∨ cell2041.check = true :=
  Or.inl (by decide +kernel)

def cell2042 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 13, 21], ![12, 156, 180, 324, 516], 13089970/10^8, 171116660/10^8⟩
theorem cell2042_ok : cell2042.linearCheck = true ∨ cell2042.check = true :=
  Or.inl (by decide +kernel)

def cell2043 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 14, 20], ![12, 156, 180, 348, 492], 13089970/10^8, 144495982/10^8⟩
theorem cell2043_ok : cell2043.linearCheck = true ∨ cell2043.check = true :=
  Or.inl (by decide +kernel)

def cell2044 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 14, 21], ![12, 156, 180, 348, 516], 13089970/10^8, 169449292/10^8⟩
theorem cell2044_ok : cell2044.linearCheck = true ∨ cell2044.check = true :=
  Or.inl (by decide +kernel)

def cell2045 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 14, 22], ![12, 156, 180, 348, 540], 13089970/10^8, 192350846/10^8⟩
theorem cell2045_ok : cell2045.linearCheck = true ∨ cell2045.check = true :=
  Or.inr (by decide +kernel)

def cell2046 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 15, 20], ![12, 156, 180, 372, 492], 13089970/10^8, 154789940/10^8⟩
theorem cell2046_ok : cell2046.linearCheck = true ∨ cell2046.check = true :=
  Or.inl (by decide +kernel)

def cell2047 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 15, 21], ![12, 156, 180, 372, 516], 13089970/10^8, 178308439/10^8⟩
theorem cell2047_ok : cell2047.linearCheck = true ∨ cell2047.check = true :=
  Or.inl (by decide +kernel)

def cell2048 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 16, 20], ![12, 156, 180, 396, 492], 13089970/10^8, 173570540/10^8⟩
theorem cell2048_ok : cell2048.linearCheck = true ∨ cell2048.check = true :=
  Or.inl (by decide +kernel)

def cell2049 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 18, 18], ![12, 156, 180, 444, 444], 13089970/10^8, 174042682/10^8⟩
theorem cell2049_ok : cell2049.linearCheck = true ∨ cell2049.check = true :=
  Or.inl (by decide +kernel)

def cell2050 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 20, 22], ![12, 156, 180, 492, 540], 13089970/10^8, 313399930/10^8⟩
theorem cell2050_ok : cell2050.linearCheck = true ∨ cell2050.check = true :=
  Or.inl (by decide +kernel)

def cell2051 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 21, 21], ![12, 156, 180, 516, 516], 13089970/10^8, 317490091/10^8⟩
theorem cell2051_ok : cell2051.linearCheck = true ∨ cell2051.check = true :=
  Or.inl (by decide +kernel)

def cell2052 : QuadraticCell :=
  ⟨24, ![0, 6, 7, 21, 22], ![12, 156, 180, 516, 540], 13089970/10^8, 336493505/10^8⟩
theorem cell2052_ok : cell2052.linearCheck = true ∨ cell2052.check = true :=
  Or.inl (by decide +kernel)

def cell2053 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 8, 8], ![12, 156, 204, 204, 204], 13089970/10^8, 350220233/10^8⟩
theorem cell2053_ok : cell2053.linearCheck = true ∨ cell2053.check = true :=
  Or.inl (by decide +kernel)

def cell2054 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 8, 9], ![12, 156, 204, 204, 228], 13089970/10^8, 332082669/10^8⟩
theorem cell2054_ok : cell2054.linearCheck = true ∨ cell2054.check = true :=
  Or.inl (by decide +kernel)

def cell2055 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 8, 10], ![12, 156, 204, 204, 252], 13089970/10^8, 310405943/10^8⟩
theorem cell2055_ok : cell2055.linearCheck = true ∨ cell2055.check = true :=
  Or.inl (by decide +kernel)

def cell2056 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 8, 15], ![12, 156, 204, 204, 372], 13089970/10^8, 191563751/10^8⟩
theorem cell2056_ok : cell2056.linearCheck = true ∨ cell2056.check = true :=
  Or.inr (by decide +kernel)

def cell2057 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 8, 16], ![12, 156, 204, 204, 396], 13089970/10^8, 180373933/10^8⟩
theorem cell2057_ok : cell2057.linearCheck = true ∨ cell2057.check = true :=
  Or.inr (by decide +kernel)

def cell2058 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 8, 17], ![12, 156, 204, 204, 420], 13089970/10^8, 179218414/10^8⟩
theorem cell2058_ok : cell2058.linearCheck = true ∨ cell2058.check = true :=
  Or.inl (by decide +kernel)

def cell2059 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 8, 18], ![12, 156, 204, 204, 444], 13089970/10^8, 188357214/10^8⟩
theorem cell2059_ok : cell2059.linearCheck = true ∨ cell2059.check = true :=
  Or.inr (by decide +kernel)

def cell2060 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 9, 9], ![12, 156, 204, 228, 228], 13089970/10^8, 315065949/10^8⟩
theorem cell2060_ok : cell2060.linearCheck = true ∨ cell2060.check = true :=
  Or.inl (by decide +kernel)

def cell2061 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 9, 14], ![12, 156, 204, 228, 348], 13089970/10^8, 194432273/10^8⟩
theorem cell2061_ok : cell2061.linearCheck = true ∨ cell2061.check = true :=
  Or.inr (by decide +kernel)

def cell2062 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 9, 15], ![12, 156, 204, 228, 372], 13089970/10^8, 173721680/10^8⟩
theorem cell2062_ok : cell2062.linearCheck = true ∨ cell2062.check = true :=
  Or.inl (by decide +kernel)

def cell2063 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 9, 16], ![12, 156, 204, 228, 396], 13089970/10^8, 160201577/10^8⟩
theorem cell2063_ok : cell2063.linearCheck = true ∨ cell2063.check = true :=
  Or.inl (by decide +kernel)

def cell2064 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 9, 17], ![12, 156, 204, 228, 420], 13089970/10^8, 156740377/10^8⟩
theorem cell2064_ok : cell2064.linearCheck = true ∨ cell2064.check = true :=
  Or.inl (by decide +kernel)

def cell2065 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 9, 18], ![12, 156, 204, 228, 444], 13089970/10^8, 164204089/10^8⟩
theorem cell2065_ok : cell2065.linearCheck = true ∨ cell2065.check = true :=
  Or.inl (by decide +kernel)

def cell2066 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 9, 19], ![12, 156, 204, 228, 468], 13089970/10^8, 180797155/10^8⟩
theorem cell2066_ok : cell2066.linearCheck = true ∨ cell2066.check = true :=
  Or.inr (by decide +kernel)

def cell2067 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 10, 14], ![12, 156, 204, 252, 348], 13089970/10^8, 175209838/10^8⟩
theorem cell2067_ok : cell2067.linearCheck = true ∨ cell2067.check = true :=
  Or.inl (by decide +kernel)

def cell2068 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 10, 15], ![12, 156, 204, 252, 372], 13089970/10^8, 153057383/10^8⟩
theorem cell2068_ok : cell2068.linearCheck = true ∨ cell2068.check = true :=
  Or.inl (by decide +kernel)

def cell2069 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 10, 18], ![12, 156, 204, 252, 444], 13089970/10^8, 138477717/10^8⟩
theorem cell2069_ok : cell2069.linearCheck = true ∨ cell2069.check = true :=
  Or.inl (by decide +kernel)

def cell2070 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 10, 19], ![12, 156, 204, 252, 468], 13089970/10^8, 154715685/10^8⟩
theorem cell2070_ok : cell2070.linearCheck = true ∨ cell2070.check = true :=
  Or.inl (by decide +kernel)

def cell2071 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 10, 20], ![12, 156, 204, 252, 492], 13089970/10^8, 177257651/10^8⟩
theorem cell2071_ok : cell2071.linearCheck = true ∨ cell2071.check = true :=
  Or.inl (by decide +kernel)

def cell2072 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 11, 13], ![12, 156, 204, 276, 324], 13089970/10^8, 179050709/10^8⟩
theorem cell2072_ok : cell2072.linearCheck = true ∨ cell2072.check = true :=
  Or.inl (by decide +kernel)

def cell2073 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 11, 14], ![12, 156, 204, 276, 348], 13089970/10^8, 153262247/10^8⟩
theorem cell2073_ok : cell2073.linearCheck = true ∨ cell2073.check = true :=
  Or.inl (by decide +kernel)

def cell2074 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 11, 15], ![12, 156, 204, 276, 372], 13089970/10^8, 129995673/10^8⟩
theorem cell2074_ok : cell2074.linearCheck = true ∨ cell2074.check = true :=
  Or.inl (by decide +kernel)

def cell2075 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 11, 18], ![12, 156, 204, 276, 444], 13089970/10^8, 112465064/10^8⟩
theorem cell2075_ok : cell2075.linearCheck = true ∨ cell2075.check = true :=
  Or.inl (by decide +kernel)

def cell2076 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 11, 19], ![12, 156, 204, 276, 468], 13089970/10^8, 129335889/10^8⟩
theorem cell2076_ok : cell2076.linearCheck = true ∨ cell2076.check = true :=
  Or.inl (by decide +kernel)

def cell2077 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 11, 20], ![12, 156, 204, 276, 492], 13089970/10^8, 152470786/10^8⟩
theorem cell2077_ok : cell2077.linearCheck = true ∨ cell2077.check = true :=
  Or.inl (by decide +kernel)

def cell2078 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 11, 21], ![12, 156, 204, 276, 516], 13089970/10^8, 178221205/10^8⟩
theorem cell2078_ok : cell2078.linearCheck = true ∨ cell2078.check = true :=
  Or.inl (by decide +kernel)

def cell2079 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 12, 12], ![12, 156, 204, 300, 300], 13089970/10^8, 180847611/10^8⟩
theorem cell2079_ok : cell2079.linearCheck = true ∨ cell2079.check = true :=
  Or.inr (by decide +kernel)

def cell2080 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 12, 13], ![12, 156, 204, 300, 324], 13089970/10^8, 155103724/10^8⟩
theorem cell2080_ok : cell2080.linearCheck = true ∨ cell2080.check = true :=
  Or.inl (by decide +kernel)

def cell2081 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 13, 13], ![12, 156, 204, 324, 324], 13089970/10^8, 129504589/10^8⟩
theorem cell2081_ok : cell2081.linearCheck = true ∨ cell2081.check = true :=
  Or.inl (by decide +kernel)

def cell2082 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 16, 20], ![12, 156, 204, 396, 492], 13089970/10^8, 149144886/10^8⟩
theorem cell2082_ok : cell2082.linearCheck = true ∨ cell2082.check = true :=
  Or.inl (by decide +kernel)

def cell2083 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 16, 21], ![12, 156, 204, 396, 516], 13089970/10^8, 170629445/10^8⟩
theorem cell2083_ok : cell2083.linearCheck = true ∨ cell2083.check = true :=
  Or.inl (by decide +kernel)

def cell2084 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 16, 22], ![12, 156, 204, 396, 540], 13089970/10^8, 189386026/10^8⟩
theorem cell2084_ok : cell2084.linearCheck = true ∨ cell2084.check = true :=
  Or.inr (by decide +kernel)

def cell2085 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 17, 20], ![12, 156, 204, 420, 492], 13089970/10^8, 173530840/10^8⟩
theorem cell2085_ok : cell2085.linearCheck = true ∨ cell2085.check = true :=
  Or.inl (by decide +kernel)

def cell2086 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 21, 22], ![12, 156, 204, 516, 540], 13089970/10^8, 310979598/10^8⟩
theorem cell2086_ok : cell2086.linearCheck = true ∨ cell2086.check = true :=
  Or.inl (by decide +kernel)

def cell2087 : QuadraticCell :=
  ⟨24, ![0, 6, 8, 22, 22], ![12, 156, 204, 540, 540], 13089970/10^8, 330633988/10^8⟩
theorem cell2087_ok : cell2087.linearCheck = true ∨ cell2087.check = true :=
  Or.inl (by decide +kernel)

def cell2088 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 9, 14], ![12, 156, 228, 228, 348], 13089970/10^8, 180691524/10^8⟩
theorem cell2088_ok : cell2088.linearCheck = true ∨ cell2088.check = true :=
  Or.inr (by decide +kernel)

def cell2089 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 9, 15], ![12, 156, 228, 228, 372], 13089970/10^8, 158192099/10^8⟩
theorem cell2089_ok : cell2089.linearCheck = true ∨ cell2089.check = true :=
  Or.inl (by decide +kernel)

def cell2090 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 9, 16], ![12, 156, 228, 228, 396], 13089970/10^8, 141976411/10^8⟩
theorem cell2090_ok : cell2090.linearCheck = true ∨ cell2090.check = true :=
  Or.inl (by decide +kernel)

def cell2091 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 9, 17], ![12, 156, 228, 228, 420], 13089970/10^8, 135568502/10^8⟩
theorem cell2091_ok : cell2091.linearCheck = true ∨ cell2091.check = true :=
  Or.inl (by decide +kernel)

def cell2092 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 9, 18], ![12, 156, 228, 228, 444], 13089970/10^8, 140749751/10^8⟩
theorem cell2092_ok : cell2092.linearCheck = true ∨ cell2092.check = true :=
  Or.inl (by decide +kernel)

def cell2093 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 9, 19], ![12, 156, 228, 228, 468], 13089970/10^8, 156060106/10^8⟩
theorem cell2093_ok : cell2093.linearCheck = true ∨ cell2093.check = true :=
  Or.inl (by decide +kernel)

def cell2094 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 10, 13], ![12, 156, 228, 252, 324], 13089970/10^8, 189845653/10^8⟩
theorem cell2094_ok : cell2094.linearCheck = true ∨ cell2094.check = true :=
  Or.inr (by decide +kernel)

def cell2095 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 10, 14], ![12, 156, 228, 252, 348], 13089970/10^8, 163891825/10^8⟩
theorem cell2095_ok : cell2095.linearCheck = true ∨ cell2095.check = true :=
  Or.inl (by decide +kernel)

def cell2096 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 10, 15], ![12, 156, 228, 252, 372], 13089970/10^8, 139959299/10^8⟩
theorem cell2096_ok : cell2096.linearCheck = true ∨ cell2096.check = true :=
  Or.inl (by decide +kernel)

def cell2097 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 10, 18], ![12, 156, 228, 252, 444], 13089970/10^8, 115499405/10^8⟩
theorem cell2097_ok : cell2097.linearCheck = true ∨ cell2097.check = true :=
  Or.inl (by decide +kernel)

def cell2098 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 10, 19], ![12, 156, 228, 252, 468], 13089970/10^8, 130079260/10^8⟩
theorem cell2098_ok : cell2098.linearCheck = true ∨ cell2098.check = true :=
  Or.inl (by decide +kernel)

def cell2099 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 10, 20], ![12, 156, 228, 252, 492], 13089970/10^8, 151945452/10^8⟩
theorem cell2099_ok : cell2099.linearCheck = true ∨ cell2099.check = true :=
  Or.inl (by decide +kernel)

def cell2100 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 10, 21], ![12, 156, 228, 252, 516], 13089970/10^8, 177257651/10^8⟩
theorem cell2100_ok : cell2100.linearCheck = true ∨ cell2100.check = true :=
  Or.inl (by decide +kernel)

def cell2101 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 11, 13], ![12, 156, 228, 276, 324], 13089970/10^8, 170437090/10^8⟩
theorem cell2101_ok : cell2101.linearCheck = true ∨ cell2101.check = true :=
  Or.inl (by decide +kernel)

def cell2102 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 11, 14], ![12, 156, 228, 276, 348], 13089970/10^8, 144331990/10^8⟩
theorem cell2102_ok : cell2102.linearCheck = true ∨ cell2102.check = true :=
  Or.inl (by decide +kernel)

def cell2103 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 11, 15], ![12, 156, 228, 276, 372], 13089970/10^8, 119336843/10^8⟩
theorem cell2103_ok : cell2103.linearCheck = true ∨ cell2103.check = true :=
  Or.inl (by decide +kernel)

def cell2104 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 11, 18], ![12, 156, 228, 276, 444], 13089970/10^8, 89402400/10^8⟩
theorem cell2104_ok : cell2104.linearCheck = true ∨ cell2104.check = true :=
  Or.inl (by decide +kernel)

def cell2105 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 11, 19], ![12, 156, 228, 276, 468], 13089970/10^8, 104363819/10^8⟩
theorem cell2105_ok : cell2105.linearCheck = true ∨ cell2105.check = true :=
  Or.inl (by decide +kernel)

def cell2106 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 11, 20], ![12, 156, 228, 276, 492], 13089970/10^8, 126865481/10^8⟩
theorem cell2106_ok : cell2106.linearCheck = true ∨ cell2106.check = true :=
  Or.inl (by decide +kernel)

def cell2107 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 11, 21], ![12, 156, 228, 276, 516], 13089970/10^8, 152470786/10^8⟩
theorem cell2107_ok : cell2107.linearCheck = true ∨ cell2107.check = true :=
  Or.inl (by decide +kernel)

def cell2108 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 12, 12], ![12, 156, 228, 300, 300], 13089970/10^8, 173140935/10^8⟩
theorem cell2108_ok : cell2108.linearCheck = true ∨ cell2108.check = true :=
  Or.inl (by decide +kernel)

def cell2109 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 12, 13], ![12, 156, 228, 300, 324], 13089970/10^8, 148359609/10^8⟩
theorem cell2109_ok : cell2109.linearCheck = true ∨ cell2109.check = true :=
  Or.inl (by decide +kernel)

def cell2110 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 13, 13], ![12, 156, 228, 324, 324], 13089970/10^8, 124122240/10^8⟩
theorem cell2110_ok : cell2110.linearCheck = true ∨ cell2110.check = true :=
  Or.inl (by decide +kernel)

def cell2111 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 16, 20], ![12, 156, 228, 396, 492], 13089970/10^8, 129371377/10^8⟩
theorem cell2111_ok : cell2111.linearCheck = true ∨ cell2111.check = true :=
  Or.inl (by decide +kernel)

def cell2112 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 16, 21], ![12, 156, 228, 396, 516], 13089970/10^8, 149144886/10^8⟩
theorem cell2112_ok : cell2112.linearCheck = true ∨ cell2112.check = true :=
  Or.inl (by decide +kernel)

def cell2113 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 16, 22], ![12, 156, 228, 396, 540], 13089970/10^8, 166374071/10^8⟩
theorem cell2113_ok : cell2113.linearCheck = true ∨ cell2113.check = true :=
  Or.inl (by decide +kernel)

def cell2114 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 16, 23], ![12, 156, 228, 396, 564], 13089970/10^8, 180761979/10^8⟩
theorem cell2114_ok : cell2114.linearCheck = true ∨ cell2114.check = true :=
  Or.inr (by decide +kernel)

def cell2115 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 17, 20], ![12, 156, 228, 420, 492], 13089970/10^8, 154674578/10^8⟩
theorem cell2115_ok : cell2115.linearCheck = true ∨ cell2115.check = true :=
  Or.inl (by decide +kernel)

def cell2116 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 17, 21], ![12, 156, 228, 420, 516], 13089970/10^8, 173530840/10^8⟩
theorem cell2116_ok : cell2116.linearCheck = true ∨ cell2116.check = true :=
  Or.inl (by decide +kernel)

def cell2117 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 17, 22], ![12, 156, 228, 420, 540], 13089970/10^8, 189477832/10^8⟩
theorem cell2117_ok : cell2117.linearCheck = true ∨ cell2117.check = true :=
  Or.inr (by decide +kernel)

def cell2118 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 18, 20], ![12, 156, 228, 444, 492], 13089970/10^8, 180766167/10^8⟩
theorem cell2118_ok : cell2118.linearCheck = true ∨ cell2118.check = true :=
  Or.inr (by decide +kernel)

def cell2119 : QuadraticCell :=
  ⟨24, ![0, 6, 9, 22, 22], ![12, 156, 228, 540, 540], 13089970/10^8, 307100099/10^8⟩
theorem cell2119_ok : cell2119.linearCheck = true ∨ cell2119.check = true :=
  Or.inr (by decide +kernel)

def cell2120 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 10, 13], ![12, 156, 252, 252, 324], 13089970/10^8, 175880525/10^8⟩
theorem cell2120_ok : cell2120.linearCheck = true ∨ cell2120.check = true :=
  Or.inl (by decide +kernel)

def cell2121 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 10, 14], ![12, 156, 252, 252, 348], 13089970/10^8, 149781844/10^8⟩
theorem cell2121_ok : cell2121.linearCheck = true ∨ cell2121.check = true :=
  Or.inl (by decide +kernel)

def cell2122 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 10, 15], ![12, 156, 252, 252, 372], 13089970/10^8, 124560980/10^8⟩
theorem cell2122_ok : cell2122.linearCheck = true ∨ cell2122.check = true :=
  Or.inl (by decide +kernel)

def cell2123 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 11, 12], ![12, 156, 252, 276, 300], 13089970/10^8, 183242696/10^8⟩
theorem cell2123_ok : cell2123.linearCheck = true ∨ cell2123.check = true :=
  Or.inr (by decide +kernel)

def cell2124 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 11, 13], ![12, 156, 252, 276, 324], 13089970/10^8, 158927385/10^8⟩
theorem cell2124_ok : cell2124.linearCheck = true ∨ cell2124.check = true :=
  Or.inl (by decide +kernel)

def cell2125 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 11, 14], ![12, 156, 252, 276, 348], 13089970/10^8, 133125200/10^8⟩
theorem cell2125_ok : cell2125.linearCheck = true ∨ cell2125.check = true :=
  Or.inl (by decide +kernel)

def cell2126 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 11, 15], ![12, 156, 252, 276, 372], 13089970/10^8, 107166410/10^8⟩
theorem cell2126_ok : cell2126.linearCheck = true ∨ cell2126.check = true :=
  Or.inl (by decide +kernel)

def cell2127 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 12, 12], ![12, 156, 252, 300, 300], 13089970/10^8, 162491527/10^8⟩
theorem cell2127_ok : cell2127.linearCheck = true ∨ cell2127.check = true :=
  Or.inl (by decide +kernel)

def cell2128 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 12, 13], ![12, 156, 252, 300, 324], 13089970/10^8, 139284061/10^8⟩
theorem cell2128_ok : cell2128.linearCheck = true ∨ cell2128.check = true :=
  Or.inl (by decide +kernel)

def cell2129 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 13, 13], ![12, 156, 252, 324, 324], 13089970/10^8, 117301192/10^8⟩
theorem cell2129_ok : cell2129.linearCheck = true ∨ cell2129.check = true :=
  Or.inl (by decide +kernel)

def cell2130 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 18, 18], ![12, 156, 252, 444, 444], 13089970/10^8, 129001250/10^8⟩
theorem cell2130_ok : cell2130.linearCheck = true ∨ cell2130.check = true :=
  Or.inl (by decide +kernel)

def cell2131 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 18, 19], ![12, 156, 252, 444, 468], 13089970/10^8, 150727279/10^8⟩
theorem cell2131_ok : cell2131.linearCheck = true ∨ cell2131.check = true :=
  Or.inl (by decide +kernel)

def cell2132 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 18, 20], ![12, 156, 252, 444, 492], 13089970/10^8, 169957404/10^8⟩
theorem cell2132_ok : cell2132.linearCheck = true ∨ cell2132.check = true :=
  Or.inl (by decide +kernel)

def cell2133 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 18, 21], ![12, 156, 252, 444, 516], 13089970/10^8, 186337019/10^8⟩
theorem cell2133_ok : cell2133.linearCheck = true ∨ cell2133.check = true :=
  Or.inr (by decide +kernel)

def cell2134 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 19, 19], ![12, 156, 252, 468, 468], 13089970/10^8, 173663668/10^8⟩
theorem cell2134_ok : cell2134.linearCheck = true ∨ cell2134.check = true :=
  Or.inl (by decide +kernel)

def cell2135 : QuadraticCell :=
  ⟨24, ![0, 6, 10, 19, 20], ![12, 156, 252, 468, 492], 13089970/10^8, 194016497/10^8⟩
theorem cell2135_ok : cell2135.linearCheck = true ∨ cell2135.check = true :=
  Or.inr (by decide +kernel)

def cell2136 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 11, 11], ![12, 156, 276, 276, 276], 13089970/10^8, 187896979/10^8⟩
theorem cell2136_ok : cell2136.linearCheck = true ∨ cell2136.check = true :=
  Or.inr (by decide +kernel)

def cell2137 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 11, 12], ![12, 156, 276, 276, 300], 13089970/10^8, 167584138/10^8⟩
theorem cell2137_ok : cell2137.linearCheck = true ∨ cell2137.check = true :=
  Or.inl (by decide +kernel)

def cell2138 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 11, 13], ![12, 156, 276, 276, 324], 13089970/10^8, 144723307/10^8⟩
theorem cell2138_ok : cell2138.linearCheck = true ∨ cell2138.check = true :=
  Or.inl (by decide +kernel)

def cell2139 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 11, 14], ![12, 156, 276, 276, 348], 13089970/10^8, 119887464/10^8⟩
theorem cell2139_ok : cell2139.linearCheck = true ∨ cell2139.check = true :=
  Or.inl (by decide +kernel)

def cell2140 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 11, 15], ![12, 156, 276, 276, 372], 13089970/10^8, 93897858/10^8⟩
theorem cell2140_ok : cell2140.linearCheck = true ∨ cell2140.check = true :=
  Or.inl (by decide +kernel)

def cell2141 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 12, 12], ![12, 156, 276, 300, 300], 13089970/10^8, 149085811/10^8⟩
theorem cell2141_ok : cell2141.linearCheck = true ∨ cell2141.check = true :=
  Or.inl (by decide +kernel)

def cell2142 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 12, 13], ![12, 156, 276, 300, 324], 13089970/10^8, 128076135/10^8⟩
theorem cell2142_ok : cell2142.linearCheck = true ∨ cell2142.check = true :=
  Or.inl (by decide +kernel)

def cell2143 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 13, 13], ![12, 156, 276, 324, 324], 13089970/10^8, 109285774/10^8⟩
theorem cell2143_ok : cell2143.linearCheck = true ∨ cell2143.check = true :=
  Or.inl (by decide +kernel)

def cell2144 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 18, 18], ![12, 156, 276, 444, 444], 13089970/10^8, 134594304/10^8⟩
theorem cell2144_ok : cell2144.linearCheck = true ∨ cell2144.check = true :=
  Or.inl (by decide +kernel)

def cell2145 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 18, 19], ![12, 156, 276, 444, 468], 13089970/10^8, 153334709/10^8⟩
theorem cell2145_ok : cell2145.linearCheck = true ∨ cell2145.check = true :=
  Or.inl (by decide +kernel)

def cell2146 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 18, 20], ![12, 156, 276, 444, 492], 13089970/10^8, 169453760/10^8⟩
theorem cell2146_ok : cell2146.linearCheck = true ∨ cell2146.check = true :=
  Or.inl (by decide +kernel)

def cell2147 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 18, 21], ![12, 156, 276, 444, 516], 13089970/10^8, 182675061/10^8⟩
theorem cell2147_ok : cell2147.linearCheck = true ∨ cell2147.check = true :=
  Or.inr (by decide +kernel)

def cell2148 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 18, 22], ![12, 156, 276, 444, 540], 13089970/10^8, 192772057/10^8⟩
theorem cell2148_ok : cell2148.linearCheck = true ∨ cell2148.check = true :=
  Or.inr (by decide +kernel)

def cell2149 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 19, 19], ![12, 156, 276, 468, 468], 13089970/10^8, 173983926/10^8⟩
theorem cell2149_ok : cell2149.linearCheck = true ∨ cell2149.check = true :=
  Or.inl (by decide +kernel)

def cell2150 : QuadraticCell :=
  ⟨24, ![0, 6, 11, 19, 20], ![12, 156, 276, 468, 492], 13089970/10^8, 191807130/10^8⟩
theorem cell2150_ok : cell2150.linearCheck = true ∨ cell2150.check = true :=
  Or.inr (by decide +kernel)

def cell2151 : QuadraticCell :=
  ⟨24, ![0, 6, 12, 16, 20], ![12, 156, 300, 396, 492], 13089970/10^8, 131415449/10^8⟩
theorem cell2151_ok : cell2151.linearCheck = true ∨ cell2151.check = true :=
  Or.inl (by decide +kernel)

def cell2152 : QuadraticCell :=
  ⟨24, ![0, 6, 12, 16, 21], ![12, 156, 300, 396, 516], 13089970/10^8, 138984214/10^8⟩
theorem cell2152_ok : cell2152.linearCheck = true ∨ cell2152.check = true :=
  Or.inl (by decide +kernel)

def cell2153 : QuadraticCell :=
  ⟨24, ![0, 6, 12, 17, 20], ![12, 156, 300, 420, 492], 13089970/10^8, 156388274/10^8⟩
theorem cell2153_ok : cell2153.linearCheck = true ∨ cell2153.check = true :=
  Or.inl (by decide +kernel)

def cell2154 : QuadraticCell :=
  ⟨24, ![0, 6, 12, 17, 21], ![12, 156, 300, 420, 516], 13089970/10^8, 164879857/10^8⟩
theorem cell2154_ok : cell2154.linearCheck = true ∨ cell2154.check = true :=
  Or.inl (by decide +kernel)

def cell2155 : QuadraticCell :=
  ⟨24, ![0, 6, 12, 18, 18], ![12, 156, 300, 444, 444], 13089970/10^8, 150367962/10^8⟩
theorem cell2155_ok : cell2155.linearCheck = true ∨ cell2155.check = true :=
  Or.inl (by decide +kernel)

def cell2156 : QuadraticCell :=
  ⟨24, ![0, 6, 12, 18, 19], ![12, 156, 300, 444, 468], 13089970/10^8, 166293923/10^8⟩
theorem cell2156_ok : cell2156.linearCheck = true ∨ cell2156.check = true :=
  Or.inl (by decide +kernel)

def cell2157 : QuadraticCell :=
  ⟨24, ![0, 6, 12, 18, 20], ![12, 156, 300, 444, 492], 13089970/10^8, 179374549/10^8⟩
theorem cell2157_ok : cell2157.linearCheck = true ∨ cell2157.check = true :=
  Or.inl (by decide +kernel)

def cell2158 : QuadraticCell :=
  ⟨24, ![0, 6, 12, 18, 21], ![12, 156, 300, 444, 516], 13089970/10^8, 189386026/10^8⟩
theorem cell2158_ok : cell2158.linearCheck = true ∨ cell2158.check = true :=
  Or.inr (by decide +kernel)

def cell2159 : QuadraticCell :=
  ⟨24, ![0, 6, 12, 19, 19], ![12, 156, 300, 468, 468], 13089970/10^8, 184552920/10^8⟩
theorem cell2159_ok : cell2159.linearCheck = true ∨ cell2159.check = true :=
  Or.inr (by decide +kernel)

def cell2160 : QuadraticCell :=
  ⟨24, ![0, 6, 13, 16, 20], ![12, 156, 324, 396, 492], 13089970/10^8, 151961127/10^8⟩
theorem cell2160_ok : cell2160.linearCheck = true ∨ cell2160.check = true :=
  Or.inl (by decide +kernel)

def cell2161 : QuadraticCell :=
  ⟨24, ![0, 6, 13, 16, 21], ![12, 156, 324, 396, 516], 13089970/10^8, 156388274/10^8⟩
theorem cell2161_ok : cell2161.linearCheck = true ∨ cell2161.check = true :=
  Or.inl (by decide +kernel)

def cell2162 : QuadraticCell :=
  ⟨24, ![0, 6, 13, 17, 20], ![12, 156, 324, 420, 492], 13089970/10^8, 175957210/10^8⟩
theorem cell2162_ok : cell2162.linearCheck = true ∨ cell2162.check = true :=
  Or.inl (by decide +kernel)

def cell2163 : QuadraticCell :=
  ⟨24, ![0, 6, 13, 17, 21], ![12, 156, 324, 420, 516], 13089970/10^8, 181679749/10^8⟩
theorem cell2163_ok : cell2163.linearCheck = true ∨ cell2163.check = true :=
  Or.inr (by decide +kernel)

def cell2164 : QuadraticCell :=
  ⟨24, ![0, 6, 13, 18, 18], ![12, 156, 324, 444, 444], 13089970/10^8, 172683800/10^8⟩
theorem cell2164_ok : cell2164.linearCheck = true ∨ cell2164.check = true :=
  Or.inl (by decide +kernel)

def cell2165 : QuadraticCell :=
  ⟨24, ![0, 6, 13, 18, 19], ![12, 156, 324, 444, 468], 13089970/10^8, 186715933/10^8⟩
theorem cell2165_ok : cell2165.linearCheck = true ∨ cell2165.check = true :=
  Or.inr (by decide +kernel)

def cell2166 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 14, 20], ![12, 156, 348, 348, 492], 13089970/10^8, 125291438/10^8⟩
theorem cell2166_ok : cell2166.linearCheck = true ∨ cell2166.check = true :=
  Or.inl (by decide +kernel)

def cell2167 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 14, 21], ![12, 156, 348, 348, 516], 13089970/10^8, 127896555/10^8⟩
theorem cell2167_ok : cell2167.linearCheck = true ∨ cell2167.check = true :=
  Or.inl (by decide +kernel)

def cell2168 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 14, 22], ![12, 156, 348, 348, 540], 13089970/10^8, 129001250/10^8⟩
theorem cell2168_ok : cell2168.linearCheck = true ∨ cell2168.check = true :=
  Or.inl (by decide +kernel)

def cell2169 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 14, 23], ![12, 156, 348, 348, 564], 13089970/10^8, 128568991/10^8⟩
theorem cell2169_ok : cell2169.linearCheck = true ∨ cell2169.check = true :=
  Or.inl (by decide +kernel)

def cell2170 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 15, 20], ![12, 156, 348, 372, 492], 13089970/10^8, 151396555/10^8⟩
theorem cell2170_ok : cell2170.linearCheck = true ∨ cell2170.check = true :=
  Or.inl (by decide +kernel)

def cell2171 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 15, 21], ![12, 156, 348, 372, 516], 13089970/10^8, 153559439/10^8⟩
theorem cell2171_ok : cell2171.linearCheck = true ∨ cell2171.check = true :=
  Or.inl (by decide +kernel)

def cell2172 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 15, 22], ![12, 156, 348, 372, 540], 13089970/10^8, 153334709/10^8⟩
theorem cell2172_ok : cell2172.linearCheck = true ∨ cell2172.check = true :=
  Or.inl (by decide +kernel)

def cell2173 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 15, 23], ![12, 156, 348, 372, 564], 13089970/10^8, 150727279/10^8⟩
theorem cell2173_ok : cell2173.linearCheck = true ∨ cell2173.check = true :=
  Or.inl (by decide +kernel)

def cell2174 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 16, 18], ![12, 156, 348, 396, 444], 13089970/10^8, 162197910/10^8⟩
theorem cell2174_ok : cell2174.linearCheck = true ∨ cell2174.check = true :=
  Or.inl (by decide +kernel)

def cell2175 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 16, 19], ![12, 156, 348, 396, 468], 13089970/10^8, 170901081/10^8⟩
theorem cell2175_ok : cell2175.linearCheck = true ∨ cell2175.check = true :=
  Or.inl (by decide +kernel)

def cell2176 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 16, 20], ![12, 156, 348, 396, 492], 13089970/10^8, 176725354/10^8⟩
theorem cell2176_ok : cell2176.linearCheck = true ∨ cell2176.check = true :=
  Or.inl (by decide +kernel)

def cell2177 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 16, 21], ![12, 156, 348, 396, 516], 13089970/10^8, 179566692/10^8⟩
theorem cell2177_ok : cell2177.linearCheck = true ∨ cell2177.check = true :=
  Or.inr (by decide +kernel)

def cell2178 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 16, 22], ![12, 156, 348, 396, 540], 13089970/10^8, 179374549/10^8⟩
theorem cell2178_ok : cell2178.linearCheck = true ∨ cell2178.check = true :=
  Or.inl (by decide +kernel)

def cell2179 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 16, 23], ![12, 156, 348, 396, 564], 13089970/10^8, 176152339/10^8⟩
theorem cell2179_ok : cell2179.linearCheck = true ∨ cell2179.check = true :=
  Or.inl (by decide +kernel)

def cell2180 : QuadraticCell :=
  ⟨24, ![0, 6, 14, 17, 18], ![12, 156, 348, 420, 444], 13089970/10^8, 181649535/10^8⟩
theorem cell2180_ok : cell2180.linearCheck = true ∨ cell2180.check = true :=
  Or.inr (by decide +kernel)

def cell2181 : QuadraticCell :=
  ⟨24, ![0, 6, 15, 15, 20], ![12, 156, 372, 372, 492], 13089970/10^8, 177501708/10^8⟩
theorem cell2181_ok : cell2181.linearCheck = true ∨ cell2181.check = true :=
  Or.inl (by decide +kernel)

def cell2182 : QuadraticCell :=
  ⟨24, ![0, 6, 15, 15, 21], ![12, 156, 372, 372, 516], 13089970/10^8, 179350051/10^8⟩
theorem cell2182_ok : cell2182.linearCheck = true ∨ cell2182.check = true :=
  Or.inl (by decide +kernel)

def cell2183 : QuadraticCell :=
  ⟨24, ![0, 6, 15, 15, 22], ![12, 156, 372, 372, 540], 13089970/10^8, 178170454/10^8⟩
theorem cell2183_ok : cell2183.linearCheck = true ∨ cell2183.check = true :=
  Or.inl (by decide +kernel)

def cell2184 : QuadraticCell :=
  ⟨24, ![0, 6, 15, 15, 23], ![12, 156, 372, 372, 564], 13089970/10^8, 173983926/10^8⟩
theorem cell2184_ok : cell2184.linearCheck = true ∨ cell2184.check = true :=
  Or.inl (by decide +kernel)

def cell2185 : QuadraticCell :=
  ⟨24, ![0, 6, 15, 16, 18], ![12, 156, 372, 396, 444], 13089970/10^8, 187553675/10^8⟩
theorem cell2185_ok : cell2185.linearCheck = true ∨ cell2185.check = true :=
  Or.inr (by decide +kernel)

def cell2186 : QuadraticCell :=
  ⟨24, ![0, 6, 17, 18, 22], ![12, 156, 420, 444, 540], 13089970/10^8, 304986020/10^8⟩
theorem cell2186_ok : cell2186.linearCheck = true ∨ cell2186.check = true :=
  Or.inr (by decide +kernel)

def cell2187 : QuadraticCell :=
  ⟨24, ![0, 6, 17, 19, 20], ![12, 156, 420, 468, 492], 13089970/10^8, 315056132/10^8⟩
theorem cell2187_ok : cell2187.linearCheck = true ∨ cell2187.check = true :=
  Or.inl (by decide +kernel)

def cell2188 : QuadraticCell :=
  ⟨24, ![0, 6, 17, 19, 21], ![12, 156, 420, 468, 516], 13089970/10^8, 322695783/10^8⟩
theorem cell2188_ok : cell2188.linearCheck = true ∨ cell2188.check = true :=
  Or.inl (by decide +kernel)

def cell2189 : QuadraticCell :=
  ⟨24, ![0, 6, 17, 19, 22], ![12, 156, 420, 468, 540], 13089970/10^8, 325671013/10^8⟩
theorem cell2189_ok : cell2189.linearCheck = true ∨ cell2189.check = true :=
  Or.inl (by decide +kernel)

def cell2190 : QuadraticCell :=
  ⟨24, ![0, 6, 18, 18, 22], ![12, 156, 444, 444, 540], 13089970/10^8, 328994711/10^8⟩
theorem cell2190_ok : cell2190.linearCheck = true ∨ cell2190.check = true :=
  Or.inl (by decide +kernel)

def cell2191 : QuadraticCell :=
  ⟨24, ![0, 6, 18, 19, 22], ![12, 156, 444, 468, 540], 13089970/10^8, 350141658/10^8⟩
theorem cell2191_ok : cell2191.linearCheck = true ∨ cell2191.check = true :=
  Or.inl (by decide +kernel)

def cell2192 : QuadraticCell :=
  ⟨24, ![0, 6, 19, 19, 22], ![12, 156, 468, 468, 540], 13089970/10^8, 371919090/10^8⟩
theorem cell2192_ok : cell2192.linearCheck = true ∨ cell2192.check = true :=
  Or.inl (by decide +kernel)

def cell2193 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 7, 10], ![12, 180, 180, 180, 252], 13089970/10^8, 328583408/10^8⟩
theorem cell2193_ok : cell2193.linearCheck = true ∨ cell2193.check = true :=
  Or.inl (by decide +kernel)

def cell2194 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 7, 11], ![12, 180, 180, 180, 276], 13089970/10^8, 303630259/10^8⟩
theorem cell2194_ok : cell2194.linearCheck = true ∨ cell2194.check = true :=
  Or.inr (by decide +kernel)

def cell2195 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 8, 8], ![12, 180, 180, 204, 204], 13089970/10^8, 356500220/10^8⟩
theorem cell2195_ok : cell2195.linearCheck = true ∨ cell2195.check = true :=
  Or.inl (by decide +kernel)

def cell2196 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 8, 9], ![12, 180, 180, 204, 228], 13089970/10^8, 338498054/10^8⟩
theorem cell2196_ok : cell2196.linearCheck = true ∨ cell2196.check = true :=
  Or.inl (by decide +kernel)

def cell2197 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 8, 10], ![12, 180, 180, 204, 252], 13089970/10^8, 316918417/10^8⟩
theorem cell2197_ok : cell2197.linearCheck = true ∨ cell2197.check = true :=
  Or.inl (by decide +kernel)

def cell2198 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 9, 9], ![12, 180, 180, 228, 228], 13089970/10^8, 321609119/10^8⟩
theorem cell2198_ok : cell2198.linearCheck = true ∨ cell2198.check = true :=
  Or.inl (by decide +kernel)

def cell2199 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 9, 10], ![12, 180, 180, 228, 252], 13089970/10^8, 301007144/10^8⟩
theorem cell2199_ok : cell2199.linearCheck = true ∨ cell2199.check = true :=
  Or.inr (by decide +kernel)

def cell2200 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 9, 15], ![12, 180, 180, 228, 372], 13089970/10^8, 180231095/10^8⟩
theorem cell2200_ok : cell2200.linearCheck = true ∨ cell2200.check = true :=
  Or.inr (by decide +kernel)

def cell2201 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 10, 14], ![12, 180, 180, 252, 348], 13089970/10^8, 181974267/10^8⟩
theorem cell2201_ok : cell2201.linearCheck = true ∨ cell2201.check = true :=
  Or.inr (by decide +kernel)

def cell2202 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 10, 15], ![12, 180, 180, 252, 372], 13089970/10^8, 159730984/10^8⟩
theorem cell2202_ok : cell2202.linearCheck = true ∨ cell2202.check = true :=
  Or.inl (by decide +kernel)

def cell2203 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 11, 13], ![12, 180, 180, 276, 324], 13089970/10^8, 185864965/10^8⟩
theorem cell2203_ok : cell2203.linearCheck = true ∨ cell2203.check = true :=
  Or.inr (by decide +kernel)

def cell2204 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 11, 14], ![12, 180, 180, 276, 348], 13089970/10^8, 160072431/10^8⟩
theorem cell2204_ok : cell2204.linearCheck = true ∨ cell2204.check = true :=
  Or.inl (by decide +kernel)

def cell2205 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 11, 15], ![12, 180, 180, 276, 372], 13089970/10^8, 136762641/10^8⟩
theorem cell2205_ok : cell2205.linearCheck = true ∨ cell2205.check = true :=
  Or.inl (by decide +kernel)

def cell2206 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 12, 20], ![12, 180, 180, 300, 492], 13089970/10^8, 135021696/10^8⟩
theorem cell2206_ok : cell2206.linearCheck = true ∨ cell2206.check = true :=
  Or.inl (by decide +kernel)

def cell2207 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 12, 21], ![12, 180, 180, 300, 516], 13089970/10^8, 160992899/10^8⟩
theorem cell2207_ok : cell2207.linearCheck = true ∨ cell2207.check = true :=
  Or.inl (by decide +kernel)

def cell2208 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 13, 20], ![12, 180, 180, 324, 492], 13089970/10^8, 121385772/10^8⟩
theorem cell2208_ok : cell2208.linearCheck = true ∨ cell2208.check = true :=
  Or.inl (by decide +kernel)

def cell2209 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 13, 21], ![12, 180, 180, 324, 516], 13089970/10^8, 147447880/10^8⟩
theorem cell2209_ok : cell2209.linearCheck = true ∨ cell2209.check = true :=
  Or.inl (by decide +kernel)

def cell2210 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 13, 22], ![12, 180, 180, 324, 540], 13089970/10^8, 172465599/10^8⟩
theorem cell2210_ok : cell2210.linearCheck = true ∨ cell2210.check = true :=
  Or.inl (by decide +kernel)

def cell2211 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 14, 20], ![12, 180, 180, 348, 492], 13089970/10^8, 119023767/10^8⟩
theorem cell2211_ok : cell2211.linearCheck = true ∨ cell2211.check = true :=
  Or.inl (by decide +kernel)

def cell2212 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 14, 21], ![12, 180, 180, 348, 516], 13089970/10^8, 144292297/10^8⟩
theorem cell2212_ok : cell2212.linearCheck = true ∨ cell2212.check = true :=
  Or.inl (by decide +kernel)

def cell2213 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 14, 22], ![12, 180, 180, 348, 540], 13089970/10^8, 167756636/10^8⟩
theorem cell2213_ok : cell2213.linearCheck = true ∨ cell2213.check = true :=
  Or.inl (by decide +kernel)

def cell2214 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 14, 23], ![12, 180, 180, 348, 564], 13089970/10^8, 188769011/10^8⟩
theorem cell2214_ok : cell2214.linearCheck = true ∨ cell2214.check = true :=
  Or.inr (by decide +kernel)

def cell2215 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 15, 20], ![12, 180, 180, 372, 492], 13089970/10^8, 128709015/10^8⟩
theorem cell2215_ok : cell2215.linearCheck = true ∨ cell2215.check = true :=
  Or.inl (by decide +kernel)

def cell2216 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 15, 21], ![12, 180, 180, 372, 516], 13089970/10^8, 152379855/10^8⟩
theorem cell2216_ok : cell2216.linearCheck = true ∨ cell2216.check = true :=
  Or.inl (by decide +kernel)

def cell2217 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 15, 22], ![12, 180, 180, 372, 540], 13089970/10^8, 173749477/10^8⟩
theorem cell2217_ok : cell2217.linearCheck = true ∨ cell2217.check = true :=
  Or.inl (by decide +kernel)

def cell2218 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 15, 23], ![12, 180, 180, 372, 564], 13089970/10^8, 192350846/10^8⟩
theorem cell2218_ok : cell2218.linearCheck = true ∨ cell2218.check = true :=
  Or.inr (by decide +kernel)

def cell2219 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 16, 20], ![12, 180, 180, 396, 492], 13089970/10^8, 147543397/10^8⟩
theorem cell2219_ok : cell2219.linearCheck = true ∨ cell2219.check = true :=
  Or.inl (by decide +kernel)

def cell2220 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 16, 21], ![12, 180, 180, 396, 516], 13089970/10^8, 169633209/10^8⟩
theorem cell2220_ok : cell2220.linearCheck = true ∨ cell2220.check = true :=
  Or.inl (by decide +kernel)

def cell2221 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 16, 22], ![12, 180, 180, 396, 540], 13089970/10^8, 189062651/10^8⟩
theorem cell2221_ok : cell2221.linearCheck = true ∨ cell2221.check = true :=
  Or.inr (by decide +kernel)

def cell2222 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 17, 20], ![12, 180, 180, 420, 492], 13089970/10^8, 171526117/10^8⟩
theorem cell2222_ok : cell2222.linearCheck = true ∨ cell2222.check = true :=
  Or.inl (by decide +kernel)

def cell2223 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 18, 18], ![12, 180, 180, 444, 444], 13089970/10^8, 148713751/10^8⟩
theorem cell2223_ok : cell2223.linearCheck = true ∨ cell2223.check = true :=
  Or.inl (by decide +kernel)

def cell2224 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 18, 19], ![12, 180, 180, 444, 468], 13089970/10^8, 174042682/10^8⟩
theorem cell2224_ok : cell2224.linearCheck = true ∨ cell2224.check = true :=
  Or.inl (by decide +kernel)

def cell2225 : QuadraticCell :=
  ⟨24, ![0, 7, 7, 21, 22], ![12, 180, 180, 516, 540], 13089970/10^8, 310434097/10^8⟩
theorem cell2225_ok : cell2225.linearCheck = true ∨ cell2225.check = true :=
  Or.inl (by decide +kernel)

def cell2226 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 8, 8], ![12, 180, 204, 204, 204], 13089970/10^8, 344134729/10^8⟩
theorem cell2226_ok : cell2226.linearCheck = true ∨ cell2226.check = true :=
  Or.inl (by decide +kernel)

def cell2227 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 8, 9], ![12, 180, 204, 204, 228], 13089970/10^8, 327465666/10^8⟩
theorem cell2227_ok : cell2227.linearCheck = true ∨ cell2227.check = true :=
  Or.inl (by decide +kernel)

def cell2228 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 8, 10], ![12, 180, 204, 204, 252], 13089970/10^8, 307034976/10^8⟩
theorem cell2228_ok : cell2228.linearCheck = true ∨ cell2228.check = true :=
  Or.inr (by decide +kernel)

def cell2229 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 8, 15], ![12, 180, 204, 204, 372], 13089970/10^8, 186051868/10^8⟩
theorem cell2229_ok : cell2229.linearCheck = true ∨ cell2229.check = true :=
  Or.inr (by decide +kernel)

def cell2230 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 8, 16], ![12, 180, 204, 204, 396], 13089970/10^8, 171725419/10^8⟩
theorem cell2230_ok : cell2230.linearCheck = true ∨ cell2230.check = true :=
  Or.inl (by decide +kernel)

def cell2231 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 8, 17], ![12, 180, 204, 204, 420], 13089970/10^8, 167014190/10^8⟩
theorem cell2231_ok : cell2231.linearCheck = true ∨ cell2231.check = true :=
  Or.inl (by decide +kernel)

def cell2232 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 8, 18], ![12, 180, 204, 204, 444], 13089970/10^8, 173021429/10^8⟩
theorem cell2232_ok : cell2232.linearCheck = true ∨ cell2232.check = true :=
  Or.inl (by decide +kernel)

def cell2233 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 9, 9], ![12, 180, 204, 228, 228], 13089970/10^8, 312092583/10^8⟩
theorem cell2233_ok : cell2233.linearCheck = true ∨ cell2233.check = true :=
  Or.inl (by decide +kernel)

def cell2234 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 9, 14], ![12, 180, 204, 228, 348], 13089970/10^8, 193866921/10^8⟩
theorem cell2234_ok : cell2234.linearCheck = true ∨ cell2234.check = true :=
  Or.inr (by decide +kernel)

def cell2235 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 9, 15], ![12, 180, 204, 228, 372], 13089970/10^8, 171108775/10^8⟩
theorem cell2235_ok : cell2235.linearCheck = true ∨ cell2235.check = true :=
  Or.inl (by decide +kernel)

def cell2236 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 9, 16], ![12, 180, 204, 228, 396], 13089970/10^8, 154271750/10^8⟩
theorem cell2236_ok : cell2236.linearCheck = true ∨ cell2236.check = true :=
  Or.inl (by decide +kernel)

def cell2237 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 9, 17], ![12, 180, 204, 228, 420], 13089970/10^8, 146705179/10^8⟩
theorem cell2237_ok : cell2237.linearCheck = true ∨ cell2237.check = true :=
  Or.inl (by decide +kernel)

def cell2238 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 9, 18], ![12, 180, 204, 228, 444], 13089970/10^8, 150337359/10^8⟩
theorem cell2238_ok : cell2238.linearCheck = true ∨ cell2238.check = true :=
  Or.inl (by decide +kernel)

def cell2239 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 9, 19], ![12, 180, 204, 228, 468], 13089970/10^8, 164204089/10^8⟩
theorem cell2239_ok : cell2239.linearCheck = true ∨ cell2239.check = true :=
  Or.inl (by decide +kernel)

def cell2240 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 10, 14], ![12, 180, 204, 252, 348], 13089970/10^8, 177320965/10^8⟩
theorem cell2240_ok : cell2240.linearCheck = true ∨ cell2240.check = true :=
  Or.inl (by decide +kernel)

def cell2241 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 10, 15], ![12, 180, 204, 252, 372], 13089970/10^8, 153262247/10^8⟩
theorem cell2241_ok : cell2241.linearCheck = true ∨ cell2241.check = true :=
  Or.inl (by decide +kernel)

def cell2242 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 10, 18], ![12, 180, 204, 252, 444], 13089970/10^8, 125611225/10^8⟩
theorem cell2242_ok : cell2242.linearCheck = true ∨ cell2242.check = true :=
  Or.inl (by decide +kernel)

def cell2243 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 10, 19], ![12, 180, 204, 252, 468], 13089970/10^8, 138477717/10^8⟩
theorem cell2243_ok : cell2243.linearCheck = true ∨ cell2243.check = true :=
  Or.inl (by decide +kernel)

def cell2244 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 10, 20], ![12, 180, 204, 252, 492], 13089970/10^8, 159194487/10^8⟩
theorem cell2244_ok : cell2244.linearCheck = true ∨ cell2244.check = true :=
  Or.inl (by decide +kernel)

def cell2245 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 11, 13], ![12, 180, 204, 276, 324], 13089970/10^8, 183950100/10^8⟩
theorem cell2245_ok : cell2245.linearCheck = true ∨ cell2245.check = true :=
  Or.inr (by decide +kernel)

def cell2246 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 11, 14], ![12, 180, 204, 276, 348], 13089970/10^8, 157844979/10^8⟩
theorem cell2246_ok : cell2246.linearCheck = true ∨ cell2246.check = true :=
  Or.inl (by decide +kernel)

def cell2247 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 11, 15], ![12, 180, 204, 276, 372], 13089970/10^8, 132827378/10^8⟩
theorem cell2247_ok : cell2247.linearCheck = true ∨ cell2247.check = true :=
  Or.inl (by decide +kernel)

def cell2248 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 11, 18], ![12, 180, 204, 276, 444], 13089970/10^8, 99659299/10^8⟩
theorem cell2248_ok : cell2248.linearCheck = true ∨ cell2248.check = true :=
  Or.inl (by decide +kernel)

def cell2249 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 11, 19], ![12, 180, 204, 276, 468], 13089970/10^8, 112465064/10^8⟩
theorem cell2249_ok : cell2249.linearCheck = true ∨ cell2249.check = true :=
  Or.inl (by decide +kernel)

def cell2250 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 11, 20], ![12, 180, 204, 276, 492], 13089970/10^8, 133609258/10^8⟩
theorem cell2250_ok : cell2250.linearCheck = true ∨ cell2250.check = true :=
  Or.inl (by decide +kernel)

def cell2251 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 11, 21], ![12, 180, 204, 276, 516], 13089970/10^8, 158702638/10^8⟩
theorem cell2251_ok : cell2251.linearCheck = true ∨ cell2251.check = true :=
  Or.inl (by decide +kernel)

def cell2252 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 12, 12], ![12, 180, 204, 300, 300], 13089970/10^8, 186647001/10^8⟩
theorem cell2252_ok : cell2252.linearCheck = true ∨ cell2252.check = true :=
  Or.inr (by decide +kernel)

def cell2253 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 12, 13], ![12, 180, 204, 300, 324], 13089970/10^8, 161828334/10^8⟩
theorem cell2253_ok : cell2253.linearCheck = true ∨ cell2253.check = true :=
  Or.inl (by decide +kernel)

def cell2254 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 13, 13], ![12, 180, 204, 324, 324], 13089970/10^8, 137487029/10^8⟩
theorem cell2254_ok : cell2254.linearCheck = true ∨ cell2254.check = true :=
  Or.inl (by decide +kernel)

def cell2255 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 16, 20], ![12, 180, 204, 396, 492], 13089970/10^8, 123300623/10^8⟩
theorem cell2255_ok : cell2255.linearCheck = true ∨ cell2255.check = true :=
  Or.inl (by decide +kernel)

def cell2256 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 16, 21], ![12, 180, 204, 396, 516], 13089970/10^8, 144543731/10^8⟩
theorem cell2256_ok : cell2256.linearCheck = true ∨ cell2256.check = true :=
  Or.inl (by decide +kernel)

def cell2257 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 16, 22], ![12, 180, 204, 396, 540], 13089970/10^8, 163345605/10^8⟩
theorem cell2257_ok : cell2257.linearCheck = true ∨ cell2257.check = true :=
  Or.inl (by decide +kernel)

def cell2258 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 16, 23], ![12, 180, 204, 396, 564], 13089970/10^8, 179374549/10^8⟩
theorem cell2258_ok : cell2258.linearCheck = true ∨ cell2258.check = true :=
  Or.inl (by decide +kernel)

def cell2259 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 17, 20], ![12, 180, 204, 420, 492], 13089970/10^8, 147957545/10^8⟩
theorem cell2259_ok : cell2259.linearCheck = true ∨ cell2259.check = true :=
  Or.inl (by decide +kernel)

def cell2260 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 17, 21], ![12, 180, 204, 420, 516], 13089970/10^8, 168115333/10^8⟩
theorem cell2260_ok : cell2260.linearCheck = true ∨ cell2260.check = true :=
  Or.inl (by decide +kernel)

def cell2261 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 17, 22], ![12, 180, 204, 420, 540], 13089970/10^8, 185484294/10^8⟩
theorem cell2261_ok : cell2261.linearCheck = true ∨ cell2261.check = true :=
  Or.inr (by decide +kernel)

def cell2262 : QuadraticCell :=
  ⟨24, ![0, 7, 8, 18, 20], ![12, 180, 204, 444, 492], 13089970/10^8, 174042682/10^8⟩
theorem cell2262_ok : cell2262.linearCheck = true ∨ cell2262.check = true :=
  Or.inl (by decide +kernel)

def cell2263 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 9, 14], ![12, 180, 228, 228, 348], 13089970/10^8, 183331026/10^8⟩
theorem cell2263_ok : cell2263.linearCheck = true ∨ cell2263.check = true :=
  Or.inr (by decide +kernel)

def cell2264 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 9, 15], ![12, 180, 228, 228, 372], 13089970/10^8, 159072609/10^8⟩
theorem cell2264_ok : cell2264.linearCheck = true ∨ cell2264.check = true :=
  Or.inl (by decide +kernel)

def cell2265 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 9, 16], ![12, 180, 228, 228, 396], 13089970/10^8, 139545308/10^8⟩
theorem cell2265_ok : cell2265.linearCheck = true ∨ cell2265.check = true :=
  Or.inl (by decide +kernel)

def cell2266 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 9, 17], ![12, 180, 228, 228, 420], 13089970/10^8, 128506989/10^8⟩
theorem cell2266_ok : cell2266.linearCheck = true ∨ cell2266.check = true :=
  Or.inl (by decide +kernel)

def cell2267 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 9, 18], ![12, 180, 228, 228, 444], 13089970/10^8, 128954237/10^8⟩
theorem cell2267_ok : cell2267.linearCheck = true ∨ cell2267.check = true :=
  Or.inl (by decide +kernel)

def cell2268 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 9, 19], ![12, 180, 228, 228, 468], 13089970/10^8, 140749751/10^8⟩
theorem cell2268_ok : cell2268.linearCheck = true ∨ cell2268.check = true :=
  Or.inl (by decide +kernel)

def cell2269 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 10, 13], ![12, 180, 228, 252, 324], 13089970/10^8, 195751718/10^8⟩
theorem cell2269_ok : cell2269.linearCheck = true ∨ cell2269.check = true :=
  Or.inr (by decide +kernel)

def cell2270 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 10, 14], ![12, 180, 228, 252, 348], 13089970/10^8, 169661816/10^8⟩
theorem cell2270_ok : cell2270.linearCheck = true ∨ cell2270.check = true :=
  Or.inl (by decide +kernel)

def cell2271 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 10, 15], ![12, 180, 228, 252, 372], 13089970/10^8, 144331990/10^8⟩
theorem cell2271_ok : cell2271.linearCheck = true ∨ cell2271.check = true :=
  Or.inl (by decide +kernel)

def cell2272 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 10, 18], ![12, 180, 228, 252, 444], 13089970/10^8, 105463636/10^8⟩
theorem cell2272_ok : cell2272.linearCheck = true ∨ cell2272.check = true :=
  Or.inl (by decide +kernel)

def cell2273 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 10, 19], ![12, 180, 228, 252, 468], 13089970/10^8, 115499405/10^8⟩
theorem cell2273_ok : cell2273.linearCheck = true ∨ cell2273.check = true :=
  Or.inl (by decide +kernel)

def cell2274 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 10, 20], ![12, 180, 228, 252, 492], 13089970/10^8, 134871770/10^8⟩
theorem cell2274_ok : cell2274.linearCheck = true ∨ cell2274.check = true :=
  Or.inl (by decide +kernel)

def cell2275 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 10, 21], ![12, 180, 228, 252, 516], 13089970/10^8, 159194487/10^8⟩
theorem cell2275_ok : cell2275.linearCheck = true ∨ cell2275.check = true :=
  Or.inl (by decide +kernel)

def cell2276 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 11, 13], ![12, 180, 228, 276, 324], 13089970/10^8, 178906815/10^8⟩
theorem cell2276_ok : cell2276.linearCheck = true ∨ cell2276.check = true :=
  Or.inl (by decide +kernel)

def cell2277 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 11, 14], ![12, 180, 228, 276, 348], 13089970/10^8, 153094116/10^8⟩
theorem cell2277_ok : cell2277.linearCheck = true ∨ cell2277.check = true :=
  Or.inl (by decide +kernel)

def cell2278 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 11, 15], ![12, 180, 228, 276, 372], 13089970/10^8, 127145127/10^8⟩
theorem cell2278_ok : cell2278.linearCheck = true ∨ cell2278.check = true :=
  Or.inl (by decide +kernel)

def cell2279 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 11, 18], ![12, 180, 228, 276, 444], 13089970/10^8, 80353833/10^8⟩
theorem cell2279_ok : cell2279.linearCheck = true ∨ cell2279.check = true :=
  Or.inl (by decide +kernel)

def cell2280 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 11, 19], ![12, 180, 228, 276, 468], 13089970/10^8, 89402400/10^8⟩
theorem cell2280_ok : cell2280.linearCheck = true ∨ cell2280.check = true :=
  Or.inl (by decide +kernel)

def cell2281 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 11, 20], ![12, 180, 228, 276, 492], 13089970/10^8, 108992236/10^8⟩
theorem cell2281_ok : cell2281.linearCheck = true ∨ cell2281.check = true :=
  Or.inl (by decide +kernel)

def cell2282 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 11, 21], ![12, 180, 228, 276, 516], 13089970/10^8, 133609258/10^8⟩
theorem cell2282_ok : cell2282.linearCheck = true ∨ cell2282.check = true :=
  Or.inl (by decide +kernel)

def cell2283 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 12, 12], ![12, 180, 228, 300, 300], 13089970/10^8, 182453808/10^8⟩
theorem cell2283_ok : cell2283.linearCheck = true ∨ cell2283.check = true :=
  Or.inr (by decide +kernel)

def cell2284 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 12, 13], ![12, 180, 228, 300, 324], 13089970/10^8, 159129451/10^8⟩
theorem cell2284_ok : cell2284.linearCheck = true ∨ cell2284.check = true :=
  Or.inl (by decide +kernel)

def cell2285 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 13, 13], ![12, 180, 228, 324, 324], 13089970/10^8, 136813519/10^8⟩
theorem cell2285_ok : cell2285.linearCheck = true ∨ cell2285.check = true :=
  Or.inl (by decide +kernel)

def cell2286 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 16, 20], ![12, 180, 228, 396, 492], 13089970/10^8, 104288848/10^8⟩
theorem cell2286_ok : cell2286.linearCheck = true ∨ cell2286.check = true :=
  Or.inl (by decide +kernel)

def cell2287 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 16, 21], ![12, 180, 228, 396, 516], 13089970/10^8, 123300623/10^8⟩
theorem cell2287_ok : cell2287.linearCheck = true ∨ cell2287.check = true :=
  Or.inl (by decide +kernel)

def cell2288 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 16, 22], ![12, 180, 228, 396, 540], 13089970/10^8, 140269080/10^8⟩
theorem cell2288_ok : cell2288.linearCheck = true ∨ cell2288.check = true :=
  Or.inl (by decide +kernel)

def cell2289 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 16, 23], ![12, 180, 228, 396, 564], 13089970/10^8, 154882191/10^8⟩
theorem cell2289_ok : cell2289.linearCheck = true ∨ cell2289.check = true :=
  Or.inl (by decide +kernel)

def cell2290 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 17, 20], ![12, 180, 228, 420, 492], 13089970/10^8, 129934876/10^8⟩
theorem cell2290_ok : cell2290.linearCheck = true ∨ cell2290.check = true :=
  Or.inl (by decide +kernel)

def cell2291 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 17, 21], ![12, 180, 228, 420, 516], 13089970/10^8, 147957545/10^8⟩
theorem cell2291_ok : cell2291.linearCheck = true ∨ cell2291.check = true :=
  Or.inl (by decide +kernel)

def cell2292 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 17, 22], ![12, 180, 228, 420, 540], 13089970/10^8, 163452036/10^8⟩
theorem cell2292_ok : cell2292.linearCheck = true ∨ cell2292.check = true :=
  Or.inl (by decide +kernel)

def cell2293 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 18, 20], ![12, 180, 228, 444, 492], 13089970/10^8, 155944634/10^8⟩
theorem cell2293_ok : cell2293.linearCheck = true ∨ cell2293.check = true :=
  Or.inl (by decide +kernel)

def cell2294 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 18, 21], ![12, 180, 228, 444, 516], 13089970/10^8, 174042682/10^8⟩
theorem cell2294_ok : cell2294.linearCheck = true ∨ cell2294.check = true :=
  Or.inl (by decide +kernel)

def cell2295 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 18, 22], ![12, 180, 228, 444, 540], 13089970/10^8, 189202198/10^8⟩
theorem cell2295_ok : cell2295.linearCheck = true ∨ cell2295.check = true :=
  Or.inr (by decide +kernel)

def cell2296 : QuadraticCell :=
  ⟨24, ![0, 7, 9, 19, 20], ![12, 180, 228, 468, 492], 13089970/10^8, 180766167/10^8⟩
theorem cell2296_ok : cell2296.linearCheck = true ∨ cell2296.check = true :=
  Or.inr (by decide +kernel)

def cell2297 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 10, 13], ![12, 180, 252, 252, 324], 13089970/10^8, 184865046/10^8⟩
theorem cell2297_ok : cell2297.linearCheck = true ∨ cell2297.check = true :=
  Or.inr (by decide +kernel)

def cell2298 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 10, 14], ![12, 180, 252, 252, 348], 13089970/10^8, 159131912/10^8⟩
theorem cell2298_ok : cell2298.linearCheck = true ∨ cell2298.check = true :=
  Or.inl (by decide +kernel)

def cell2299 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 10, 15], ![12, 180, 252, 252, 372], 13089970/10^8, 133125200/10^8⟩
theorem cell2299_ok : cell2299.linearCheck = true ∨ cell2299.check = true :=
  Or.inl (by decide +kernel)

def cell2300 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 11, 12], ![12, 180, 252, 276, 300], 13089970/10^8, 193650447/10^8⟩
theorem cell2300_ok : cell2300.linearCheck = true ∨ cell2300.check = true :=
  Or.inr (by decide +kernel)

def cell2301 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 11, 13], ![12, 180, 252, 276, 324], 13089970/10^8, 170823077/10^8⟩
theorem cell2301_ok : cell2301.linearCheck = true ∨ cell2301.check = true :=
  Or.inl (by decide +kernel)

def cell2302 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 11, 14], ![12, 180, 252, 276, 348], 13089970/10^8, 145918357/10^8⟩
theorem cell2302_ok : cell2302.linearCheck = true ∨ cell2302.check = true :=
  Or.inl (by decide +kernel)

def cell2303 : QuadraticCell :=
  ⟨24, ![0, 7, 10, 11, 15], ![12, 180, 252, 276, 372], 13089970/10^8, 119887464/10^8⟩
theorem cell2303_ok : cell2303.linearCheck = true ∨ cell2303.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell1920, cell1921, cell1922, cell1923, cell1924, cell1925, cell1926, cell1927, cell1928, cell1929, cell1930, cell1931]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1920_ok
  · exact cell1921_ok
  · exact cell1922_ok
  · exact cell1923_ok
  · exact cell1924_ok
  · exact cell1925_ok
  · exact cell1926_ok
  · exact cell1927_ok
  · exact cell1928_ok
  · exact cell1929_ok
  · exact cell1930_ok
  · exact cell1931_ok

def part1 : List QuadraticCell := [cell1932, cell1933, cell1934, cell1935, cell1936, cell1937, cell1938, cell1939, cell1940, cell1941, cell1942, cell1943]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1932_ok
  · exact cell1933_ok
  · exact cell1934_ok
  · exact cell1935_ok
  · exact cell1936_ok
  · exact cell1937_ok
  · exact cell1938_ok
  · exact cell1939_ok
  · exact cell1940_ok
  · exact cell1941_ok
  · exact cell1942_ok
  · exact cell1943_ok

def part2 : List QuadraticCell := [cell1944, cell1945, cell1946, cell1947, cell1948, cell1949, cell1950, cell1951, cell1952, cell1953, cell1954, cell1955]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1944_ok
  · exact cell1945_ok
  · exact cell1946_ok
  · exact cell1947_ok
  · exact cell1948_ok
  · exact cell1949_ok
  · exact cell1950_ok
  · exact cell1951_ok
  · exact cell1952_ok
  · exact cell1953_ok
  · exact cell1954_ok
  · exact cell1955_ok

def part3 : List QuadraticCell := [cell1956, cell1957, cell1958, cell1959, cell1960, cell1961, cell1962, cell1963, cell1964, cell1965, cell1966, cell1967]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1956_ok
  · exact cell1957_ok
  · exact cell1958_ok
  · exact cell1959_ok
  · exact cell1960_ok
  · exact cell1961_ok
  · exact cell1962_ok
  · exact cell1963_ok
  · exact cell1964_ok
  · exact cell1965_ok
  · exact cell1966_ok
  · exact cell1967_ok

def part4 : List QuadraticCell := [cell1968, cell1969, cell1970, cell1971, cell1972, cell1973, cell1974, cell1975, cell1976, cell1977, cell1978, cell1979]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1968_ok
  · exact cell1969_ok
  · exact cell1970_ok
  · exact cell1971_ok
  · exact cell1972_ok
  · exact cell1973_ok
  · exact cell1974_ok
  · exact cell1975_ok
  · exact cell1976_ok
  · exact cell1977_ok
  · exact cell1978_ok
  · exact cell1979_ok

def part5 : List QuadraticCell := [cell1980, cell1981, cell1982, cell1983, cell1984, cell1985, cell1986, cell1987, cell1988, cell1989, cell1990, cell1991]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1980_ok
  · exact cell1981_ok
  · exact cell1982_ok
  · exact cell1983_ok
  · exact cell1984_ok
  · exact cell1985_ok
  · exact cell1986_ok
  · exact cell1987_ok
  · exact cell1988_ok
  · exact cell1989_ok
  · exact cell1990_ok
  · exact cell1991_ok

def part6 : List QuadraticCell := [cell1992, cell1993, cell1994, cell1995, cell1996, cell1997, cell1998, cell1999, cell2000, cell2001, cell2002, cell2003]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1992_ok
  · exact cell1993_ok
  · exact cell1994_ok
  · exact cell1995_ok
  · exact cell1996_ok
  · exact cell1997_ok
  · exact cell1998_ok
  · exact cell1999_ok
  · exact cell2000_ok
  · exact cell2001_ok
  · exact cell2002_ok
  · exact cell2003_ok

def part7 : List QuadraticCell := [cell2004, cell2005, cell2006, cell2007, cell2008, cell2009, cell2010, cell2011, cell2012, cell2013, cell2014, cell2015]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2004_ok
  · exact cell2005_ok
  · exact cell2006_ok
  · exact cell2007_ok
  · exact cell2008_ok
  · exact cell2009_ok
  · exact cell2010_ok
  · exact cell2011_ok
  · exact cell2012_ok
  · exact cell2013_ok
  · exact cell2014_ok
  · exact cell2015_ok

def part8 : List QuadraticCell := [cell2016, cell2017, cell2018, cell2019, cell2020, cell2021, cell2022, cell2023, cell2024, cell2025, cell2026, cell2027]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2016_ok
  · exact cell2017_ok
  · exact cell2018_ok
  · exact cell2019_ok
  · exact cell2020_ok
  · exact cell2021_ok
  · exact cell2022_ok
  · exact cell2023_ok
  · exact cell2024_ok
  · exact cell2025_ok
  · exact cell2026_ok
  · exact cell2027_ok

def part9 : List QuadraticCell := [cell2028, cell2029, cell2030, cell2031, cell2032, cell2033, cell2034, cell2035, cell2036, cell2037, cell2038, cell2039]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2028_ok
  · exact cell2029_ok
  · exact cell2030_ok
  · exact cell2031_ok
  · exact cell2032_ok
  · exact cell2033_ok
  · exact cell2034_ok
  · exact cell2035_ok
  · exact cell2036_ok
  · exact cell2037_ok
  · exact cell2038_ok
  · exact cell2039_ok

def part10 : List QuadraticCell := [cell2040, cell2041, cell2042, cell2043, cell2044, cell2045, cell2046, cell2047, cell2048, cell2049, cell2050, cell2051]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2040_ok
  · exact cell2041_ok
  · exact cell2042_ok
  · exact cell2043_ok
  · exact cell2044_ok
  · exact cell2045_ok
  · exact cell2046_ok
  · exact cell2047_ok
  · exact cell2048_ok
  · exact cell2049_ok
  · exact cell2050_ok
  · exact cell2051_ok

def part11 : List QuadraticCell := [cell2052, cell2053, cell2054, cell2055, cell2056, cell2057, cell2058, cell2059, cell2060, cell2061, cell2062, cell2063]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2052_ok
  · exact cell2053_ok
  · exact cell2054_ok
  · exact cell2055_ok
  · exact cell2056_ok
  · exact cell2057_ok
  · exact cell2058_ok
  · exact cell2059_ok
  · exact cell2060_ok
  · exact cell2061_ok
  · exact cell2062_ok
  · exact cell2063_ok

def part12 : List QuadraticCell := [cell2064, cell2065, cell2066, cell2067, cell2068, cell2069, cell2070, cell2071, cell2072, cell2073, cell2074, cell2075]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2064_ok
  · exact cell2065_ok
  · exact cell2066_ok
  · exact cell2067_ok
  · exact cell2068_ok
  · exact cell2069_ok
  · exact cell2070_ok
  · exact cell2071_ok
  · exact cell2072_ok
  · exact cell2073_ok
  · exact cell2074_ok
  · exact cell2075_ok

def part13 : List QuadraticCell := [cell2076, cell2077, cell2078, cell2079, cell2080, cell2081, cell2082, cell2083, cell2084, cell2085, cell2086, cell2087]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2076_ok
  · exact cell2077_ok
  · exact cell2078_ok
  · exact cell2079_ok
  · exact cell2080_ok
  · exact cell2081_ok
  · exact cell2082_ok
  · exact cell2083_ok
  · exact cell2084_ok
  · exact cell2085_ok
  · exact cell2086_ok
  · exact cell2087_ok

def part14 : List QuadraticCell := [cell2088, cell2089, cell2090, cell2091, cell2092, cell2093, cell2094, cell2095, cell2096, cell2097, cell2098, cell2099]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2088_ok
  · exact cell2089_ok
  · exact cell2090_ok
  · exact cell2091_ok
  · exact cell2092_ok
  · exact cell2093_ok
  · exact cell2094_ok
  · exact cell2095_ok
  · exact cell2096_ok
  · exact cell2097_ok
  · exact cell2098_ok
  · exact cell2099_ok

def part15 : List QuadraticCell := [cell2100, cell2101, cell2102, cell2103, cell2104, cell2105, cell2106, cell2107, cell2108, cell2109, cell2110, cell2111]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2100_ok
  · exact cell2101_ok
  · exact cell2102_ok
  · exact cell2103_ok
  · exact cell2104_ok
  · exact cell2105_ok
  · exact cell2106_ok
  · exact cell2107_ok
  · exact cell2108_ok
  · exact cell2109_ok
  · exact cell2110_ok
  · exact cell2111_ok

def part16 : List QuadraticCell := [cell2112, cell2113, cell2114, cell2115, cell2116, cell2117, cell2118, cell2119, cell2120, cell2121, cell2122, cell2123]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2112_ok
  · exact cell2113_ok
  · exact cell2114_ok
  · exact cell2115_ok
  · exact cell2116_ok
  · exact cell2117_ok
  · exact cell2118_ok
  · exact cell2119_ok
  · exact cell2120_ok
  · exact cell2121_ok
  · exact cell2122_ok
  · exact cell2123_ok

def part17 : List QuadraticCell := [cell2124, cell2125, cell2126, cell2127, cell2128, cell2129, cell2130, cell2131, cell2132, cell2133, cell2134, cell2135]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2124_ok
  · exact cell2125_ok
  · exact cell2126_ok
  · exact cell2127_ok
  · exact cell2128_ok
  · exact cell2129_ok
  · exact cell2130_ok
  · exact cell2131_ok
  · exact cell2132_ok
  · exact cell2133_ok
  · exact cell2134_ok
  · exact cell2135_ok

def part18 : List QuadraticCell := [cell2136, cell2137, cell2138, cell2139, cell2140, cell2141, cell2142, cell2143, cell2144, cell2145, cell2146, cell2147]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2136_ok
  · exact cell2137_ok
  · exact cell2138_ok
  · exact cell2139_ok
  · exact cell2140_ok
  · exact cell2141_ok
  · exact cell2142_ok
  · exact cell2143_ok
  · exact cell2144_ok
  · exact cell2145_ok
  · exact cell2146_ok
  · exact cell2147_ok

def part19 : List QuadraticCell := [cell2148, cell2149, cell2150, cell2151, cell2152, cell2153, cell2154, cell2155, cell2156, cell2157, cell2158, cell2159]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2148_ok
  · exact cell2149_ok
  · exact cell2150_ok
  · exact cell2151_ok
  · exact cell2152_ok
  · exact cell2153_ok
  · exact cell2154_ok
  · exact cell2155_ok
  · exact cell2156_ok
  · exact cell2157_ok
  · exact cell2158_ok
  · exact cell2159_ok

def part20 : List QuadraticCell := [cell2160, cell2161, cell2162, cell2163, cell2164, cell2165, cell2166, cell2167, cell2168, cell2169, cell2170, cell2171]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2160_ok
  · exact cell2161_ok
  · exact cell2162_ok
  · exact cell2163_ok
  · exact cell2164_ok
  · exact cell2165_ok
  · exact cell2166_ok
  · exact cell2167_ok
  · exact cell2168_ok
  · exact cell2169_ok
  · exact cell2170_ok
  · exact cell2171_ok

def part21 : List QuadraticCell := [cell2172, cell2173, cell2174, cell2175, cell2176, cell2177, cell2178, cell2179, cell2180, cell2181, cell2182, cell2183]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2172_ok
  · exact cell2173_ok
  · exact cell2174_ok
  · exact cell2175_ok
  · exact cell2176_ok
  · exact cell2177_ok
  · exact cell2178_ok
  · exact cell2179_ok
  · exact cell2180_ok
  · exact cell2181_ok
  · exact cell2182_ok
  · exact cell2183_ok

def part22 : List QuadraticCell := [cell2184, cell2185, cell2186, cell2187, cell2188, cell2189, cell2190, cell2191, cell2192, cell2193, cell2194, cell2195]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2184_ok
  · exact cell2185_ok
  · exact cell2186_ok
  · exact cell2187_ok
  · exact cell2188_ok
  · exact cell2189_ok
  · exact cell2190_ok
  · exact cell2191_ok
  · exact cell2192_ok
  · exact cell2193_ok
  · exact cell2194_ok
  · exact cell2195_ok

def part23 : List QuadraticCell := [cell2196, cell2197, cell2198, cell2199, cell2200, cell2201, cell2202, cell2203, cell2204, cell2205, cell2206, cell2207]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2196_ok
  · exact cell2197_ok
  · exact cell2198_ok
  · exact cell2199_ok
  · exact cell2200_ok
  · exact cell2201_ok
  · exact cell2202_ok
  · exact cell2203_ok
  · exact cell2204_ok
  · exact cell2205_ok
  · exact cell2206_ok
  · exact cell2207_ok

def part24 : List QuadraticCell := [cell2208, cell2209, cell2210, cell2211, cell2212, cell2213, cell2214, cell2215, cell2216, cell2217, cell2218, cell2219]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2208_ok
  · exact cell2209_ok
  · exact cell2210_ok
  · exact cell2211_ok
  · exact cell2212_ok
  · exact cell2213_ok
  · exact cell2214_ok
  · exact cell2215_ok
  · exact cell2216_ok
  · exact cell2217_ok
  · exact cell2218_ok
  · exact cell2219_ok

def part25 : List QuadraticCell := [cell2220, cell2221, cell2222, cell2223, cell2224, cell2225, cell2226, cell2227, cell2228, cell2229, cell2230, cell2231]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2220_ok
  · exact cell2221_ok
  · exact cell2222_ok
  · exact cell2223_ok
  · exact cell2224_ok
  · exact cell2225_ok
  · exact cell2226_ok
  · exact cell2227_ok
  · exact cell2228_ok
  · exact cell2229_ok
  · exact cell2230_ok
  · exact cell2231_ok

def part26 : List QuadraticCell := [cell2232, cell2233, cell2234, cell2235, cell2236, cell2237, cell2238, cell2239, cell2240, cell2241, cell2242, cell2243]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2232_ok
  · exact cell2233_ok
  · exact cell2234_ok
  · exact cell2235_ok
  · exact cell2236_ok
  · exact cell2237_ok
  · exact cell2238_ok
  · exact cell2239_ok
  · exact cell2240_ok
  · exact cell2241_ok
  · exact cell2242_ok
  · exact cell2243_ok

def part27 : List QuadraticCell := [cell2244, cell2245, cell2246, cell2247, cell2248, cell2249, cell2250, cell2251, cell2252, cell2253, cell2254, cell2255]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2244_ok
  · exact cell2245_ok
  · exact cell2246_ok
  · exact cell2247_ok
  · exact cell2248_ok
  · exact cell2249_ok
  · exact cell2250_ok
  · exact cell2251_ok
  · exact cell2252_ok
  · exact cell2253_ok
  · exact cell2254_ok
  · exact cell2255_ok

def part28 : List QuadraticCell := [cell2256, cell2257, cell2258, cell2259, cell2260, cell2261, cell2262, cell2263, cell2264, cell2265, cell2266, cell2267]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2256_ok
  · exact cell2257_ok
  · exact cell2258_ok
  · exact cell2259_ok
  · exact cell2260_ok
  · exact cell2261_ok
  · exact cell2262_ok
  · exact cell2263_ok
  · exact cell2264_ok
  · exact cell2265_ok
  · exact cell2266_ok
  · exact cell2267_ok

def part29 : List QuadraticCell := [cell2268, cell2269, cell2270, cell2271, cell2272, cell2273, cell2274, cell2275, cell2276, cell2277, cell2278, cell2279]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2268_ok
  · exact cell2269_ok
  · exact cell2270_ok
  · exact cell2271_ok
  · exact cell2272_ok
  · exact cell2273_ok
  · exact cell2274_ok
  · exact cell2275_ok
  · exact cell2276_ok
  · exact cell2277_ok
  · exact cell2278_ok
  · exact cell2279_ok

def part30 : List QuadraticCell := [cell2280, cell2281, cell2282, cell2283, cell2284, cell2285, cell2286, cell2287, cell2288, cell2289, cell2290, cell2291]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2280_ok
  · exact cell2281_ok
  · exact cell2282_ok
  · exact cell2283_ok
  · exact cell2284_ok
  · exact cell2285_ok
  · exact cell2286_ok
  · exact cell2287_ok
  · exact cell2288_ok
  · exact cell2289_ok
  · exact cell2290_ok
  · exact cell2291_ok

def part31 : List QuadraticCell := [cell2292, cell2293, cell2294, cell2295, cell2296, cell2297, cell2298, cell2299, cell2300, cell2301, cell2302, cell2303]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell2292_ok
  · exact cell2293_ok
  · exact cell2294_ok
  · exact cell2295_ok
  · exact cell2296_ok
  · exact cell2297_ok
  · exact cell2298_ok
  · exact cell2299_ok
  · exact cell2300_ok
  · exact cell2301_ok
  · exact cell2302_ok
  · exact cell2303_ok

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
end Profiles24_1920_2304
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles24_1920_2304.all_physical
