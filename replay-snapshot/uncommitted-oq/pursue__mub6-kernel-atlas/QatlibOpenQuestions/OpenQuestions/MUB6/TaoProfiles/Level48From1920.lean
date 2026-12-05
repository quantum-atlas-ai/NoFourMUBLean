module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_1920_2304

def cell1920 : QuadraticCell :=
  ⟨48, ![0, 14, 17, 40, 40], ![6, 174, 210, 486, 486], 6544985/10^8, 213062046/10^8⟩
theorem cell1920_ok : cell1920.linearCheck = true ∨ cell1920.check = true :=
  Or.inr (by decide +kernel)

def cell1921 : QuadraticCell :=
  ⟨48, ![0, 14, 17, 41, 46], ![6, 174, 210, 498, 558], 6544985/10^8, 278004011/10^8⟩
theorem cell1921_ok : cell1921.linearCheck = true ∨ cell1921.check = true :=
  Or.inl (by decide +kernel)

def cell1922 : QuadraticCell :=
  ⟨48, ![0, 14, 17, 42, 44], ![6, 174, 210, 510, 534], 6544985/10^8, 274688429/10^8⟩
theorem cell1922_ok : cell1922.linearCheck = true ∨ cell1922.check = true :=
  Or.inr (by decide +kernel)

def cell1923 : QuadraticCell :=
  ⟨48, ![0, 14, 17, 42, 45], ![6, 174, 210, 510, 546], 6544985/10^8, 282657084/10^8⟩
theorem cell1923_ok : cell1923.linearCheck = true ∨ cell1923.check = true :=
  Or.inl (by decide +kernel)

def cell1924 : QuadraticCell :=
  ⟨48, ![0, 14, 17, 42, 46], ![6, 174, 210, 510, 558], 6544985/10^8, 289628458/10^8⟩
theorem cell1924_ok : cell1924.linearCheck = true ∨ cell1924.check = true :=
  Or.inl (by decide +kernel)

def cell1925 : QuadraticCell :=
  ⟨48, ![0, 14, 17, 43, 43], ![6, 174, 210, 522, 522], 6544985/10^8, 275842718/10^8⟩
theorem cell1925_ok : cell1925.linearCheck = true ∨ cell1925.check = true :=
  Or.inr (by decide +kernel)

def cell1926 : QuadraticCell :=
  ⟨48, ![0, 14, 17, 43, 44], ![6, 174, 210, 522, 534], 6544985/10^8, 285035898/10^8⟩
theorem cell1926_ok : cell1926.linearCheck = true ∨ cell1926.check = true :=
  Or.inl (by decide +kernel)

def cell1927 : QuadraticCell :=
  ⟨48, ![0, 14, 17, 43, 45], ![6, 174, 210, 522, 546], 6544985/10^8, 293287065/10^8⟩
theorem cell1927_ok : cell1927.linearCheck = true ∨ cell1927.check = true :=
  Or.inl (by decide +kernel)

def cell1928 : QuadraticCell :=
  ⟨48, ![0, 14, 17, 43, 46], ![6, 174, 210, 522, 558], 6544985/10^8, 300537977/10^8⟩
theorem cell1928_ok : cell1928.linearCheck = true ∨ cell1928.check = true :=
  Or.inl (by decide +kernel)

def cell1929 : QuadraticCell :=
  ⟨48, ![0, 14, 18, 18, 26], ![6, 174, 222, 222, 318], 6544985/10^8, 215355619/10^8⟩
theorem cell1929_ok : cell1929.linearCheck = true ∨ cell1929.check = true :=
  Or.inr (by decide +kernel)

def cell1930 : QuadraticCell :=
  ⟨48, ![0, 14, 18, 18, 27], ![6, 174, 222, 222, 330], 6544985/10^8, 202279336/10^8⟩
theorem cell1930_ok : cell1930.linearCheck = true ∨ cell1930.check = true :=
  Or.inl (by decide +kernel)

def cell1931 : QuadraticCell :=
  ⟨48, ![0, 14, 18, 19, 26], ![6, 174, 222, 234, 318], 6544985/10^8, 208832946/10^8⟩
theorem cell1931_ok : cell1931.linearCheck = true ∨ cell1931.check = true :=
  Or.inl (by decide +kernel)

def cell1932 : QuadraticCell :=
  ⟨48, ![0, 14, 18, 19, 27], ![6, 174, 222, 234, 330], 6544985/10^8, 195757987/10^8⟩
theorem cell1932_ok : cell1932.linearCheck = true ∨ cell1932.check = true :=
  Or.inl (by decide +kernel)

def cell1933 : QuadraticCell :=
  ⟨48, ![0, 14, 18, 22, 23], ![6, 174, 222, 270, 282], 6544985/10^8, 220098678/10^8⟩
theorem cell1933_ok : cell1933.linearCheck = true ∨ cell1933.check = true :=
  Or.inr (by decide +kernel)

def cell1934 : QuadraticCell :=
  ⟨48, ![0, 14, 18, 22, 24], ![6, 174, 222, 270, 294], 6544985/10^8, 208709668/10^8⟩
theorem cell1934_ok : cell1934.linearCheck = true ∨ cell1934.check = true :=
  Or.inl (by decide +kernel)

def cell1935 : QuadraticCell :=
  ⟨48, ![0, 14, 18, 22, 25], ![6, 174, 222, 270, 306], 6544985/10^8, 196719626/10^8⟩
theorem cell1935_ok : cell1935.linearCheck = true ∨ cell1935.check = true :=
  Or.inl (by decide +kernel)

def cell1936 : QuadraticCell :=
  ⟨48, ![0, 14, 18, 23, 23], ![6, 174, 222, 282, 282], 6544985/10^8, 209673328/10^8⟩
theorem cell1936_ok : cell1936.linearCheck = true ∨ cell1936.check = true :=
  Or.inl (by decide +kernel)

def cell1937 : QuadraticCell :=
  ⟨48, ![0, 14, 18, 23, 24], ![6, 174, 222, 282, 294], 6544985/10^8, 198540878/10^8⟩
theorem cell1937_ok : cell1937.linearCheck = true ∨ cell1937.check = true :=
  Or.inl (by decide +kernel)

def cell1938 : QuadraticCell :=
  ⟨48, ![0, 14, 18, 23, 25], ![6, 174, 222, 282, 306], 6544985/10^8, 186783059/10^8⟩
theorem cell1938_ok : cell1938.linearCheck = true ∨ cell1938.check = true :=
  Or.inl (by decide +kernel)

def cell1939 : QuadraticCell :=
  ⟨48, ![0, 14, 19, 19, 26], ![6, 174, 234, 234, 318], 6544985/10^8, 202944726/10^8⟩
theorem cell1939_ok : cell1939.linearCheck = true ∨ cell1939.check = true :=
  Or.inl (by decide +kernel)

def cell1940 : QuadraticCell :=
  ⟨48, ![0, 14, 19, 19, 27], ![6, 174, 234, 234, 330], 6544985/10^8, 189914861/10^8⟩
theorem cell1940_ok : cell1940.linearCheck = true ∨ cell1940.check = true :=
  Or.inl (by decide +kernel)

def cell1941 : QuadraticCell :=
  ⟨48, ![0, 14, 19, 22, 23], ![6, 174, 234, 270, 282], 6544985/10^8, 215134802/10^8⟩
theorem cell1941_ok : cell1941.linearCheck = true ∨ cell1941.check = true :=
  Or.inr (by decide +kernel)

def cell1942 : QuadraticCell :=
  ⟨48, ![0, 14, 19, 22, 24], ![6, 174, 234, 270, 294], 6544985/10^8, 204134197/10^8⟩
theorem cell1942_ok : cell1942.linearCheck = true ∨ cell1942.check = true :=
  Or.inl (by decide +kernel)

def cell1943 : QuadraticCell :=
  ⟨48, ![0, 14, 19, 22, 25], ![6, 174, 234, 270, 306], 6544985/10^8, 192488005/10^8⟩
theorem cell1943_ok : cell1943.linearCheck = true ∨ cell1943.check = true :=
  Or.inl (by decide +kernel)

def cell1944 : QuadraticCell :=
  ⟨48, ![0, 14, 19, 23, 23], ![6, 174, 234, 282, 282], 6544985/10^8, 205179966/10^8⟩
theorem cell1944_ok : cell1944.linearCheck = true ∨ cell1944.check = true :=
  Or.inl (by decide +kernel)

def cell1945 : QuadraticCell :=
  ⟨48, ![0, 14, 19, 23, 24], ![6, 174, 234, 282, 294], 6544985/10^8, 194488775/10^8⟩
theorem cell1945_ok : cell1945.linearCheck = true ∨ cell1945.check = true :=
  Or.inl (by decide +kernel)

def cell1946 : QuadraticCell :=
  ⟨48, ![0, 14, 19, 23, 25], ![6, 174, 234, 282, 306], 6544985/10^8, 183131894/10^8⟩
theorem cell1946_ok : cell1946.linearCheck = true ∨ cell1946.check = true :=
  Or.inl (by decide +kernel)

def cell1947 : QuadraticCell :=
  ⟨48, ![0, 15, 15, 18, 22], ![6, 186, 186, 222, 270], 6544985/10^8, 278336643/10^8⟩
theorem cell1947_ok : cell1947.linearCheck = true ∨ cell1947.check = true :=
  Or.inl (by decide +kernel)

def cell1948 : QuadraticCell :=
  ⟨48, ![0, 15, 15, 19, 22], ![6, 186, 186, 234, 270], 6544985/10^8, 270178971/10^8⟩
theorem cell1948_ok : cell1948.linearCheck = true ∨ cell1948.check = true :=
  Or.inr (by decide +kernel)

def cell1949 : QuadraticCell :=
  ⟨48, ![0, 15, 15, 20, 20], ![6, 186, 186, 246, 246], 6544985/10^8, 282684692/10^8⟩
theorem cell1949_ok : cell1949.linearCheck = true ∨ cell1949.check = true :=
  Or.inl (by decide +kernel)

def cell1950 : QuadraticCell :=
  ⟨48, ![0, 15, 15, 20, 21], ![6, 186, 186, 246, 258], 6544985/10^8, 272270894/10^8⟩
theorem cell1950_ok : cell1950.linearCheck = true ∨ cell1950.check = true :=
  Or.inr (by decide +kernel)

def cell1951 : QuadraticCell :=
  ⟨48, ![0, 15, 15, 23, 23], ![6, 186, 186, 282, 282], 6544985/10^8, 217683583/10^8⟩
theorem cell1951_ok : cell1951.linearCheck = true ∨ cell1951.check = true :=
  Or.inr (by decide +kernel)

def cell1952 : QuadraticCell :=
  ⟨48, ![0, 15, 15, 41, 44], ![6, 186, 186, 498, 534], 6544985/10^8, 275108752/10^8⟩
theorem cell1952_ok : cell1952.linearCheck = true ∨ cell1952.check = true :=
  Or.inr (by decide +kernel)

def cell1953 : QuadraticCell :=
  ⟨48, ![0, 15, 15, 41, 45], ![6, 186, 186, 498, 546], 6544985/10^8, 283082737/10^8⟩
theorem cell1953_ok : cell1953.linearCheck = true ∨ cell1953.check = true :=
  Or.inl (by decide +kernel)

def cell1954 : QuadraticCell :=
  ⟨48, ![0, 15, 15, 42, 43], ![6, 186, 186, 510, 522], 6544985/10^8, 277247875/10^8⟩
theorem cell1954_ok : cell1954.linearCheck = true ∨ cell1954.check = true :=
  Or.inr (by decide +kernel)

def cell1955 : QuadraticCell :=
  ⟨48, ![0, 15, 15, 43, 43], ![6, 186, 186, 522, 522], 6544985/10^8, 287522485/10^8⟩
theorem cell1955_ok : cell1955.linearCheck = true ∨ cell1955.check = true :=
  Or.inl (by decide +kernel)

def cell1956 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 18, 20], ![6, 186, 198, 222, 246], 6544985/10^8, 296716250/10^8⟩
theorem cell1956_ok : cell1956.linearCheck = true ∨ cell1956.check = true :=
  Or.inl (by decide +kernel)

def cell1957 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 18, 21], ![6, 186, 198, 222, 258], 6544985/10^8, 286117117/10^8⟩
theorem cell1957_ok : cell1957.linearCheck = true ∨ cell1957.check = true :=
  Or.inl (by decide +kernel)

def cell1958 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 18, 22], ![6, 186, 198, 222, 270], 6544985/10^8, 274765453/10^8⟩
theorem cell1958_ok : cell1958.linearCheck = true ∨ cell1958.check = true :=
  Or.inr (by decide +kernel)

def cell1959 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 18, 27], ![6, 186, 198, 222, 330], 6544985/10^8, 211285473/10^8⟩
theorem cell1959_ok : cell1959.linearCheck = true ∨ cell1959.check = true :=
  Or.inl (by decide +kernel)

def cell1960 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 19, 20], ![6, 186, 198, 234, 246], 6544985/10^8, 288505420/10^8⟩
theorem cell1960_ok : cell1960.linearCheck = true ∨ cell1960.check = true :=
  Or.inl (by decide +kernel)

def cell1961 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 19, 21], ![6, 186, 198, 234, 258], 6544985/10^8, 278187696/10^8⟩
theorem cell1961_ok : cell1961.linearCheck = true ∨ cell1961.check = true :=
  Or.inl (by decide +kernel)

def cell1962 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 19, 26], ![6, 186, 198, 234, 318], 6544985/10^8, 217213909/10^8⟩
theorem cell1962_ok : cell1962.linearCheck = true ∨ cell1962.check = true :=
  Or.inr (by decide +kernel)

def cell1963 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 19, 27], ![6, 186, 198, 234, 330], 6544985/10^8, 204138058/10^8⟩
theorem cell1963_ok : cell1963.linearCheck = true ∨ cell1963.check = true :=
  Or.inl (by decide +kernel)

def cell1964 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 20, 20], ![6, 186, 198, 246, 246], 6544985/10^8, 279346474/10^8⟩
theorem cell1964_ok : cell1964.linearCheck = true ∨ cell1964.check = true :=
  Or.inl (by decide +kernel)

def cell1965 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 20, 21], ![6, 186, 198, 246, 258], 6544985/10^8, 269307904/10^8⟩
theorem cell1965_ok : cell1965.linearCheck = true ∨ cell1965.check = true :=
  Or.inr (by decide +kernel)

def cell1966 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 20, 25], ![6, 186, 198, 246, 306], 6544985/10^8, 222165151/10^8⟩
theorem cell1966_ok : cell1966.linearCheck = true ∨ cell1966.check = true :=
  Or.inr (by decide +kernel)

def cell1967 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 21, 25], ![6, 186, 198, 258, 306], 6544985/10^8, 213246789/10^8⟩
theorem cell1967_ok : cell1967.linearCheck = true ∨ cell1967.check = true :=
  Or.inr (by decide +kernel)

def cell1968 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 22, 24], ![6, 186, 198, 270, 294], 6544985/10^8, 215808659/10^8⟩
theorem cell1968_ok : cell1968.linearCheck = true ∨ cell1968.check = true :=
  Or.inr (by decide +kernel)

def cell1969 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 22, 25], ![6, 186, 198, 270, 306], 6544985/10^8, 203522500/10^8⟩
theorem cell1969_ok : cell1969.linearCheck = true ∨ cell1969.check = true :=
  Or.inl (by decide +kernel)

def cell1970 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 23, 23], ![6, 186, 198, 282, 282], 6544985/10^8, 216687642/10^8⟩
theorem cell1970_ok : cell1970.linearCheck = true ∨ cell1970.check = true :=
  Or.inr (by decide +kernel)

def cell1971 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 23, 24], ![6, 186, 198, 282, 294], 6544985/10^8, 205157912/10^8⟩
theorem cell1971_ok : cell1971.linearCheck = true ∨ cell1971.check = true :=
  Or.inl (by decide +kernel)

def cell1972 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 23, 25], ![6, 186, 198, 282, 306], 6544985/10^8, 193050110/10^8⟩
theorem cell1972_ok : cell1972.linearCheck = true ∨ cell1972.check = true :=
  Or.inl (by decide +kernel)

def cell1973 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 38, 42], ![6, 186, 198, 462, 510], 6544985/10^8, 208173769/10^8⟩
theorem cell1973_ok : cell1973.linearCheck = true ∨ cell1973.check = true :=
  Or.inl (by decide +kernel)

def cell1974 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 38, 43], ![6, 186, 198, 462, 522], 6544985/10^8, 217251956/10^8⟩
theorem cell1974_ok : cell1974.linearCheck = true ∨ cell1974.check = true :=
  Or.inr (by decide +kernel)

def cell1975 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 40, 40], ![6, 186, 198, 486, 486], 6544985/10^8, 211518896/10^8⟩
theorem cell1975_ok : cell1975.linearCheck = true ∨ cell1975.check = true :=
  Or.inl (by decide +kernel)

def cell1976 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 41, 46], ![6, 186, 198, 498, 558], 6544985/10^8, 277261402/10^8⟩
theorem cell1976_ok : cell1976.linearCheck = true ∨ cell1976.check = true :=
  Or.inr (by decide +kernel)

def cell1977 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 42, 44], ![6, 186, 198, 510, 534], 6544985/10^8, 273764421/10^8⟩
theorem cell1977_ok : cell1977.linearCheck = true ∨ cell1977.check = true :=
  Or.inr (by decide +kernel)

def cell1978 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 42, 45], ![6, 186, 198, 510, 546], 6544985/10^8, 281855699/10^8⟩
theorem cell1978_ok : cell1978.linearCheck = true ∨ cell1978.check = true :=
  Or.inl (by decide +kernel)

def cell1979 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 42, 46], ![6, 186, 198, 510, 558], 6544985/10^8, 288955740/10^8⟩
theorem cell1979_ok : cell1979.linearCheck = true ∨ cell1979.check = true :=
  Or.inl (by decide +kernel)

def cell1980 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 43, 43], ![6, 186, 198, 522, 522], 6544985/10^8, 274903527/10^8⟩
theorem cell1980_ok : cell1980.linearCheck = true ∨ cell1980.check = true :=
  Or.inr (by decide +kernel)

def cell1981 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 43, 44], ![6, 186, 198, 522, 534], 6544985/10^8, 284205690/10^8⟩
theorem cell1981_ok : cell1981.linearCheck = true ∨ cell1981.check = true :=
  Or.inl (by decide +kernel)

def cell1982 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 43, 45], ![6, 186, 198, 522, 546], 6544985/10^8, 292573232/10^8⟩
theorem cell1982_ok : cell1982.linearCheck = true ∨ cell1982.check = true :=
  Or.inl (by decide +kernel)

def cell1983 : QuadraticCell :=
  ⟨48, ![0, 15, 16, 43, 46], ![6, 186, 198, 522, 558], 6544985/10^8, 299946725/10^8⟩
theorem cell1983_ok : cell1983.linearCheck = true ∨ cell1983.check = true :=
  Or.inl (by decide +kernel)

def cell1984 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 18, 20], ![6, 186, 210, 222, 246], 6544985/10^8, 291456473/10^8⟩
theorem cell1984_ok : cell1984.linearCheck = true ∨ cell1984.check = true :=
  Or.inl (by decide +kernel)

def cell1985 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 18, 21], ![6, 186, 210, 222, 258], 6544985/10^8, 281186248/10^8⟩
theorem cell1985_ok : cell1985.linearCheck = true ∨ cell1985.check = true :=
  Or.inl (by decide +kernel)

def cell1986 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 18, 22], ![6, 186, 210, 222, 270], 6544985/10^8, 270130053/10^8⟩
theorem cell1986_ok : cell1986.linearCheck = true ∨ cell1986.check = true :=
  Or.inr (by decide +kernel)

def cell1987 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 18, 26], ![6, 186, 210, 222, 318], 6544985/10^8, 220337781/10^8⟩
theorem cell1987_ok : cell1987.linearCheck = true ∨ cell1987.check = true :=
  Or.inr (by decide +kernel)

def cell1988 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 18, 27], ![6, 186, 210, 222, 330], 6544985/10^8, 207259906/10^8⟩
theorem cell1988_ok : cell1988.linearCheck = true ∨ cell1988.check = true :=
  Or.inl (by decide +kernel)

def cell1989 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 19, 20], ![6, 186, 210, 234, 246], 6544985/10^8, 283676339/10^8⟩
theorem cell1989_ok : cell1989.linearCheck = true ∨ cell1989.check = true :=
  Or.inl (by decide +kernel)

def cell1990 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 19, 21], ![6, 186, 210, 234, 258], 6544985/10^8, 273718178/10^8⟩
theorem cell1990_ok : cell1990.linearCheck = true ∨ cell1990.check = true :=
  Or.inr (by decide +kernel)

def cell1991 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 19, 26], ![6, 186, 210, 234, 318], 6544985/10^8, 213866723/10^8⟩
theorem cell1991_ok : cell1991.linearCheck = true ∨ cell1991.check = true :=
  Or.inr (by decide +kernel)

def cell1992 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 19, 27], ![6, 186, 210, 234, 330], 6544985/10^8, 200793448/10^8⟩
theorem cell1992_ok : cell1992.linearCheck = true ∨ cell1992.check = true :=
  Or.inl (by decide +kernel)

def cell1993 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 20, 20], ![6, 186, 210, 246, 246], 6544985/10^8, 274931805/10^8⟩
theorem cell1993_ok : cell1993.linearCheck = true ∨ cell1993.check = true :=
  Or.inr (by decide +kernel)

def cell1994 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 20, 25], ![6, 186, 210, 246, 306], 6544985/10^8, 219316318/10^8⟩
theorem cell1994_ok : cell1994.linearCheck = true ∨ cell1994.check = true :=
  Or.inr (by decide +kernel)

def cell1995 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 21, 24], ![6, 186, 210, 258, 294], 6544985/10^8, 223181245/10^8⟩
theorem cell1995_ok : cell1995.linearCheck = true ∨ cell1995.check = true :=
  Or.inr (by decide +kernel)

def cell1996 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 21, 25], ![6, 186, 210, 258, 306], 6544985/10^8, 210980674/10^8⟩
theorem cell1996_ok : cell1996.linearCheck = true ∨ cell1996.check = true :=
  Or.inl (by decide +kernel)

def cell1997 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 22, 24], ![6, 186, 210, 270, 294], 6544985/10^8, 213804622/10^8⟩
theorem cell1997_ok : cell1997.linearCheck = true ∨ cell1997.check = true :=
  Or.inr (by decide +kernel)

def cell1998 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 22, 25], ![6, 186, 210, 270, 306], 6544985/10^8, 201820589/10^8⟩
theorem cell1998_ok : cell1998.linearCheck = true ∨ cell1998.check = true :=
  Or.inl (by decide +kernel)

def cell1999 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 23, 23], ![6, 186, 210, 282, 282], 6544985/10^8, 214770175/10^8⟩
theorem cell1999_ok : cell1999.linearCheck = true ∨ cell1999.check = true :=
  Or.inr (by decide +kernel)

def cell2000 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 23, 24], ![6, 186, 210, 282, 294], 6544985/10^8, 203643767/10^8⟩
theorem cell2000_ok : cell2000.linearCheck = true ∨ cell2000.check = true :=
  Or.inl (by decide +kernel)

def cell2001 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 23, 25], ![6, 186, 210, 282, 306], 6544985/10^8, 191886588/10^8⟩
theorem cell2001_ok : cell2001.linearCheck = true ∨ cell2001.check = true :=
  Or.inl (by decide +kernel)

def cell2002 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 38, 42], ![6, 186, 210, 462, 510], 6544985/10^8, 197245386/10^8⟩
theorem cell2002_ok : cell2002.linearCheck = true ∨ cell2002.check = true :=
  Or.inl (by decide +kernel)

def cell2003 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 38, 43], ![6, 186, 210, 462, 522], 6544985/10^8, 206003134/10^8⟩
theorem cell2003_ok : cell2003.linearCheck = true ∨ cell2003.check = true :=
  Or.inl (by decide +kernel)

def cell2004 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 39, 42], ![6, 186, 210, 474, 510], 6544985/10^8, 209630790/10^8⟩
theorem cell2004_ok : cell2004.linearCheck = true ∨ cell2004.check = true :=
  Or.inl (by decide +kernel)

def cell2005 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 39, 43], ![6, 186, 210, 474, 522], 6544985/10^8, 218570300/10^8⟩
theorem cell2005_ok : cell2005.linearCheck = true ∨ cell2005.check = true :=
  Or.inr (by decide +kernel)

def cell2006 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 40, 40], ![6, 186, 210, 486, 486], 6544985/10^8, 200801712/10^8⟩
theorem cell2006_ok : cell2006.linearCheck = true ∨ cell2006.check = true :=
  Or.inl (by decide +kernel)

def cell2007 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 40, 41], ![6, 186, 210, 486, 498], 6544985/10^8, 211518896/10^8⟩
theorem cell2007_ok : cell2007.linearCheck = true ∨ cell2007.check = true :=
  Or.inl (by decide +kernel)

def cell2008 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 42, 46], ![6, 186, 210, 510, 558], 6544985/10^8, 276584501/10^8⟩
theorem cell2008_ok : cell2008.linearCheck = true ∨ cell2008.check = true :=
  Or.inr (by decide +kernel)

def cell2009 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 43, 45], ![6, 186, 210, 522, 546], 6544985/10^8, 280256325/10^8⟩
theorem cell2009_ok : cell2009.linearCheck = true ∨ cell2009.check = true :=
  Or.inl (by decide +kernel)

def cell2010 : QuadraticCell :=
  ⟨48, ![0, 15, 17, 43, 46], ![6, 186, 210, 522, 558], 6544985/10^8, 287473580/10^8⟩
theorem cell2010_ok : cell2010.linearCheck = true ∨ cell2010.check = true :=
  Or.inl (by decide +kernel)

def cell2011 : QuadraticCell :=
  ⟨48, ![0, 15, 18, 18, 26], ![6, 186, 222, 222, 318], 6544985/10^8, 215426226/10^8⟩
theorem cell2011_ok : cell2011.linearCheck = true ∨ cell2011.check = true :=
  Or.inr (by decide +kernel)

def cell2012 : QuadraticCell :=
  ⟨48, ![0, 15, 18, 18, 27], ![6, 186, 222, 222, 330], 6544985/10^8, 202354506/10^8⟩
theorem cell2012_ok : cell2012.linearCheck = true ∨ cell2012.check = true :=
  Or.inl (by decide +kernel)

def cell2013 : QuadraticCell :=
  ⟨48, ![0, 15, 18, 19, 26], ![6, 186, 222, 234, 318], 6544985/10^8, 209613870/10^8⟩
theorem cell2013_ok : cell2013.linearCheck = true ∨ cell2013.check = true :=
  Or.inl (by decide +kernel)

def cell2014 : QuadraticCell :=
  ⟨48, ![0, 15, 18, 19, 27], ![6, 186, 222, 234, 330], 6544985/10^8, 196590856/10^8⟩
theorem cell2014_ok : cell2014.linearCheck = true ∨ cell2014.check = true :=
  Or.inl (by decide +kernel)

def cell2015 : QuadraticCell :=
  ⟨48, ![0, 15, 18, 22, 23], ![6, 186, 222, 270, 282], 6544985/10^8, 221873383/10^8⟩
theorem cell2015_ok : cell2015.linearCheck = true ∨ cell2015.check = true :=
  Or.inr (by decide +kernel)

def cell2016 : QuadraticCell :=
  ⟨48, ![0, 15, 18, 22, 24], ![6, 186, 222, 270, 294], 6544985/10^8, 210891090/10^8⟩
theorem cell2016_ok : cell2016.linearCheck = true ∨ cell2016.check = true :=
  Or.inl (by decide +kernel)

def cell2017 : QuadraticCell :=
  ⟨48, ![0, 15, 18, 22, 25], ![6, 186, 222, 270, 306], 6544985/10^8, 199254880/10^8⟩
theorem cell2017_ok : cell2017.linearCheck = true ∨ cell2017.check = true :=
  Or.inl (by decide +kernel)

def cell2018 : QuadraticCell :=
  ⟨48, ![0, 15, 18, 23, 23], ![6, 186, 222, 282, 282], 6544985/10^8, 211939561/10^8⟩
theorem cell2018_ok : cell2018.linearCheck = true ∨ cell2018.check = true :=
  Or.inl (by decide +kernel)

def cell2019 : QuadraticCell :=
  ⟨48, ![0, 15, 18, 23, 24], ![6, 186, 222, 282, 294], 6544985/10^8, 201258315/10^8⟩
theorem cell2019_ok : cell2019.linearCheck = true ∨ cell2019.check = true :=
  Or.inl (by decide +kernel)

def cell2020 : QuadraticCell :=
  ⟨48, ![0, 15, 18, 23, 25], ![6, 186, 222, 282, 306], 6544985/10^8, 189902369/10^8⟩
theorem cell2020_ok : cell2020.linearCheck = true ∨ cell2020.check = true :=
  Or.inl (by decide +kernel)

def cell2021 : QuadraticCell :=
  ⟨48, ![0, 15, 19, 19, 26], ![6, 186, 234, 234, 318], 6544985/10^8, 204474193/10^8⟩
theorem cell2021_ok : cell2021.linearCheck = true ∨ cell2021.check = true :=
  Or.inl (by decide +kernel)

def cell2022 : QuadraticCell :=
  ⟨48, ![0, 15, 19, 19, 27], ![6, 186, 234, 234, 330], 6544985/10^8, 191548397/10^8⟩
theorem cell2022_ok : cell2022.linearCheck = true ∨ cell2022.check = true :=
  Or.inl (by decide +kernel)

def cell2023 : QuadraticCell :=
  ⟨48, ![0, 15, 19, 22, 23], ![6, 186, 234, 270, 282], 6544985/10^8, 217632056/10^8⟩
theorem cell2023_ok : cell2023.linearCheck = true ∨ cell2023.check = true :=
  Or.inr (by decide +kernel)

def cell2024 : QuadraticCell :=
  ⟨48, ![0, 15, 19, 22, 24], ![6, 186, 234, 270, 294], 6544985/10^8, 207080795/10^8⟩
theorem cell2024_ok : cell2024.linearCheck = true ∨ cell2024.check = true :=
  Or.inl (by decide +kernel)

def cell2025 : QuadraticCell :=
  ⟨48, ![0, 15, 19, 22, 25], ![6, 186, 234, 270, 306], 6544985/10^8, 195836377/10^8⟩
theorem cell2025_ok : cell2025.linearCheck = true ∨ cell2025.check = true :=
  Or.inl (by decide +kernel)

def cell2026 : QuadraticCell :=
  ⟨48, ![0, 15, 19, 23, 23], ![6, 186, 234, 282, 282], 6544985/10^8, 208208189/10^8⟩
theorem cell2026_ok : cell2026.linearCheck = true ∨ cell2026.check = true :=
  Or.inl (by decide +kernel)

def cell2027 : QuadraticCell :=
  ⟨48, ![0, 15, 19, 23, 24], ![6, 186, 234, 282, 294], 6544985/10^8, 198011797/10^8⟩
theorem cell2027_ok : cell2027.linearCheck = true ∨ cell2027.check = true :=
  Or.inl (by decide +kernel)

def cell2028 : QuadraticCell :=
  ⟨48, ![0, 15, 19, 23, 25], ![6, 186, 234, 282, 306], 6544985/10^8, 187105980/10^8⟩
theorem cell2028_ok : cell2028.linearCheck = true ∨ cell2028.check = true :=
  Or.inl (by decide +kernel)

def cell2029 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 18, 20], ![6, 198, 198, 222, 246], 6544985/10^8, 293076851/10^8⟩
theorem cell2029_ok : cell2029.linearCheck = true ∨ cell2029.check = true :=
  Or.inl (by decide +kernel)

def cell2030 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 18, 21], ![6, 198, 198, 222, 258], 6544985/10^8, 282821502/10^8⟩
theorem cell2030_ok : cell2030.linearCheck = true ∨ cell2030.check = true :=
  Or.inl (by decide +kernel)

def cell2031 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 18, 22], ![6, 198, 198, 222, 270], 6544985/10^8, 271777534/10^8⟩
theorem cell2031_ok : cell2031.linearCheck = true ∨ cell2031.check = true :=
  Or.inr (by decide +kernel)

def cell2032 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 19, 20], ![6, 198, 198, 234, 246], 6544985/10^8, 285315688/10^8⟩
theorem cell2032_ok : cell2032.linearCheck = true ∨ cell2032.check = true :=
  Or.inl (by decide +kernel)

def cell2033 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 19, 21], ![6, 198, 198, 234, 258], 6544985/10^8, 275371655/10^8⟩
theorem cell2033_ok : cell2033.linearCheck = true ∨ cell2033.check = true :=
  Or.inr (by decide +kernel)

def cell2034 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 20, 20], ![6, 198, 198, 246, 246], 6544985/10^8, 276587193/10^8⟩
theorem cell2034_ok : cell2034.linearCheck = true ∨ cell2034.check = true :=
  Or.inr (by decide +kernel)

def cell2035 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 20, 25], ![6, 198, 198, 246, 306], 6544985/10^8, 221014080/10^8⟩
theorem cell2035_ok : cell2035.linearCheck = true ∨ cell2035.check = true :=
  Or.inr (by decide +kernel)

def cell2036 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 21, 25], ![6, 198, 198, 258, 306], 6544985/10^8, 212686512/10^8⟩
theorem cell2036_ok : cell2036.linearCheck = true ∨ cell2036.check = true :=
  Or.inr (by decide +kernel)

def cell2037 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 22, 24], ![6, 198, 198, 270, 294], 6544985/10^8, 215512775/10^8⟩
theorem cell2037_ok : cell2037.linearCheck = true ∨ cell2037.check = true :=
  Or.inr (by decide +kernel)

def cell2038 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 22, 25], ![6, 198, 198, 270, 306], 6544985/10^8, 203530694/10^8⟩
theorem cell2038_ok : cell2038.linearCheck = true ∨ cell2038.check = true :=
  Or.inl (by decide +kernel)

def cell2039 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 23, 23], ![6, 198, 198, 282, 282], 6544985/10^8, 216478941/10^8⟩
theorem cell2039_ok : cell2039.linearCheck = true ∨ cell2039.check = true :=
  Or.inr (by decide +kernel)

def cell2040 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 23, 24], ![6, 198, 198, 282, 294], 6544985/10^8, 205354497/10^8⟩
theorem cell2040_ok : cell2040.linearCheck = true ∨ cell2040.check = true :=
  Or.inl (by decide +kernel)

def cell2041 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 23, 25], ![6, 198, 198, 282, 306], 6544985/10^8, 193597525/10^8⟩
theorem cell2041_ok : cell2041.linearCheck = true ∨ cell2041.check = true :=
  Or.inl (by decide +kernel)

def cell2042 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 38, 42], ![6, 198, 198, 462, 510], 6544985/10^8, 196379514/10^8⟩
theorem cell2042_ok : cell2042.linearCheck = true ∨ cell2042.check = true :=
  Or.inl (by decide +kernel)

def cell2043 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 38, 43], ![6, 198, 198, 462, 522], 6544985/10^8, 205209287/10^8⟩
theorem cell2043_ok : cell2043.linearCheck = true ∨ cell2043.check = true :=
  Or.inl (by decide +kernel)

def cell2044 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 38, 44], ![6, 198, 198, 462, 534], 6544985/10^8, 213217235/10^8⟩
theorem cell2044_ok : cell2044.linearCheck = true ∨ cell2044.check = true :=
  Or.inr (by decide +kernel)

def cell2045 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 39, 42], ![6, 198, 198, 474, 510], 6544985/10^8, 208795371/10^8⟩
theorem cell2045_ok : cell2045.linearCheck = true ∨ cell2045.check = true :=
  Or.inl (by decide +kernel)

def cell2046 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 39, 43], ![6, 198, 198, 474, 522], 6544985/10^8, 217802211/10^8⟩
theorem cell2046_ok : cell2046.linearCheck = true ∨ cell2046.check = true :=
  Or.inr (by decide +kernel)

def cell2047 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 40, 40], ![6, 198, 198, 486, 486], 6544985/10^8, 199892918/10^8⟩
theorem cell2047_ok : cell2047.linearCheck = true ∨ cell2047.check = true :=
  Or.inl (by decide +kernel)

def cell2048 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 40, 41], ![6, 198, 198, 486, 498], 6544985/10^8, 210663290/10^8⟩
theorem cell2048_ok : cell2048.linearCheck = true ∨ cell2048.check = true :=
  Or.inl (by decide +kernel)

def cell2049 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 43, 45], ![6, 198, 198, 522, 546], 6544985/10^8, 279778883/10^8⟩
theorem cell2049_ok : cell2049.linearCheck = true ∨ cell2049.check = true :=
  Or.inl (by decide +kernel)

def cell2050 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 44, 44], ![6, 198, 198, 534, 534], 6544985/10^8, 281012923/10^8⟩
theorem cell2050_ok : cell2050.linearCheck = true ∨ cell2050.check = true :=
  Or.inl (by decide +kernel)

def cell2051 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 44, 45], ![6, 198, 198, 534, 546], 6544985/10^8, 289589836/10^8⟩
theorem cell2051_ok : cell2051.linearCheck = true ∨ cell2051.check = true :=
  Or.inl (by decide +kernel)

def cell2052 : QuadraticCell :=
  ⟨48, ![0, 16, 16, 45, 45], ![6, 198, 198, 546, 546], 6544985/10^8, 298493699/10^8⟩
theorem cell2052_ok : cell2052.linearCheck = true ∨ cell2052.check = true :=
  Or.inl (by decide +kernel)

def cell2053 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 18, 20], ![6, 198, 210, 222, 246], 6544985/10^8, 288339489/10^8⟩
theorem cell2053_ok : cell2053.linearCheck = true ∨ cell2053.check = true :=
  Or.inl (by decide +kernel)

def cell2054 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 18, 21], ![6, 198, 210, 222, 258], 6544985/10^8, 278442061/10^8⟩
theorem cell2054_ok : cell2054.linearCheck = true ∨ cell2054.check = true :=
  Or.inl (by decide +kernel)

def cell2055 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 18, 22], ![6, 198, 210, 222, 270], 6544985/10^8, 267724667/10^8⟩
theorem cell2055_ok : cell2055.linearCheck = true ∨ cell2055.check = true :=
  Or.inr (by decide +kernel)

def cell2056 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 19, 20], ![6, 198, 210, 234, 246], 6544985/10^8, 281035954/10^8⟩
theorem cell2056_ok : cell2056.linearCheck = true ∨ cell2056.check = true :=
  Or.inl (by decide +kernel)

def cell2057 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 19, 21], ![6, 198, 210, 234, 258], 6544985/10^8, 271481257/10^8⟩
theorem cell2057_ok : cell2057.linearCheck = true ∨ cell2057.check = true :=
  Or.inr (by decide +kernel)

def cell2058 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 20, 20], ![6, 198, 210, 246, 246], 6544985/10^8, 272750432/10^8⟩
theorem cell2058_ok : cell2058.linearCheck = true ∨ cell2058.check = true :=
  Or.inr (by decide +kernel)

def cell2059 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 20, 25], ![6, 198, 210, 246, 306], 6544985/10^8, 218926460/10^8⟩
theorem cell2059_ok : cell2059.linearCheck = true ∨ cell2059.check = true :=
  Or.inr (by decide +kernel)

def cell2060 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 21, 24], ![6, 198, 210, 258, 294], 6544985/10^8, 223113310/10^8⟩
theorem cell2060_ok : cell2060.linearCheck = true ∨ cell2060.check = true :=
  Or.inr (by decide +kernel)

def cell2061 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 21, 25], ![6, 198, 210, 258, 306], 6544985/10^8, 211219039/10^8⟩
theorem cell2061_ok : cell2061.linearCheck = true ∨ cell2061.check = true :=
  Or.inl (by decide +kernel)

def cell2062 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 22, 23], ![6, 198, 210, 270, 282], 6544985/10^8, 225272485/10^8⟩
theorem cell2062_ok : cell2062.linearCheck = true ∨ cell2062.check = true :=
  Or.inr (by decide +kernel)

def cell2063 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 22, 24], ![6, 198, 210, 270, 294], 6544985/10^8, 214299028/10^8⟩
theorem cell2063_ok : cell2063.linearCheck = true ∨ cell2063.check = true :=
  Or.inr (by decide +kernel)

def cell2064 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 22, 25], ![6, 198, 210, 270, 306], 6544985/10^8, 202667618/10^8⟩
theorem cell2064_ok : cell2064.linearCheck = true ∨ cell2064.check = true :=
  Or.inl (by decide +kernel)

def cell2065 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 23, 23], ![6, 198, 210, 282, 282], 6544985/10^8, 215348795/10^8⟩
theorem cell2065_ok : cell2065.linearCheck = true ∨ cell2065.check = true :=
  Or.inr (by decide +kernel)

def cell2066 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 23, 24], ![6, 198, 210, 282, 294], 6544985/10^8, 204672329/10^8⟩
theorem cell2066_ok : cell2066.linearCheck = true ∨ cell2066.check = true :=
  Or.inl (by decide +kernel)

def cell2067 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 23, 25], ![6, 198, 210, 282, 306], 6544985/10^8, 193316832/10^8⟩
theorem cell2067_ok : cell2067.linearCheck = true ∨ cell2067.check = true :=
  Or.inl (by decide +kernel)

def cell2068 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 38, 42], ![6, 198, 210, 462, 510], 6544985/10^8, 185670718/10^8⟩
theorem cell2068_ok : cell2068.linearCheck = true ∨ cell2068.check = true :=
  Or.inl (by decide +kernel)

def cell2069 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 38, 43], ![6, 198, 210, 462, 522], 6544985/10^8, 194136570/10^8⟩
theorem cell2069_ok : cell2069.linearCheck = true ∨ cell2069.check = true :=
  Or.inl (by decide +kernel)

def cell2070 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 38, 44], ![6, 198, 210, 462, 534], 6544985/10^8, 201800865/10^8⟩
theorem cell2070_ok : cell2070.linearCheck = true ∨ cell2070.check = true :=
  Or.inl (by decide +kernel)

def cell2071 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 38, 45], ![6, 198, 210, 462, 546], 6544985/10^8, 208627506/10^8⟩
theorem cell2071_ok : cell2071.linearCheck = true ∨ cell2071.check = true :=
  Or.inl (by decide +kernel)

def cell2072 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 39, 42], ![6, 198, 210, 474, 510], 6544985/10^8, 197923378/10^8⟩
theorem cell2072_ok : cell2072.linearCheck = true ∨ cell2072.check = true :=
  Or.inl (by decide +kernel)

def cell2073 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 39, 43], ![6, 198, 210, 474, 522], 6544985/10^8, 206604489/10^8⟩
theorem cell2073_ok : cell2073.linearCheck = true ∨ cell2073.check = true :=
  Or.inl (by decide +kernel)

def cell2074 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 39, 44], ![6, 198, 210, 474, 534], 6544985/10^8, 214456256/10^8⟩
theorem cell2074_ok : cell2074.linearCheck = true ∨ cell2074.check = true :=
  Or.inr (by decide +kernel)

def cell2075 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 40, 40], ![6, 198, 210, 486, 486], 6544985/10^8, 189413676/10^8⟩
theorem cell2075_ok : cell2075.linearCheck = true ∨ cell2075.check = true :=
  Or.inl (by decide +kernel)

def cell2076 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 40, 41], ![6, 198, 210, 486, 498], 6544985/10^8, 199892918/10^8⟩
theorem cell2076_ok : cell2076.linearCheck = true ∨ cell2076.check = true :=
  Or.inl (by decide +kernel)

def cell2077 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 40, 42], ![6, 198, 210, 486, 510], 6544985/10^8, 209630790/10^8⟩
theorem cell2077_ok : cell2077.linearCheck = true ∨ cell2077.check = true :=
  Or.inl (by decide +kernel)

def cell2078 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 40, 43], ![6, 198, 210, 486, 522], 6544985/10^8, 218570300/10^8⟩
theorem cell2078_ok : cell2078.linearCheck = true ∨ cell2078.check = true :=
  Or.inr (by decide +kernel)

def cell2079 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 41, 41], ![6, 198, 210, 498, 498], 6544985/10^8, 210663290/10^8⟩
theorem cell2079_ok : cell2079.linearCheck = true ∨ cell2079.check = true :=
  Or.inl (by decide +kernel)

def cell2080 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 41, 42], ![6, 198, 210, 498, 510], 6544985/10^8, 220694788/10^8⟩
theorem cell2080_ok : cell2080.linearCheck = true ∨ cell2080.check = true :=
  Or.inr (by decide +kernel)

def cell2081 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 44, 45], ![6, 198, 210, 534, 546], 6544985/10^8, 277182081/10^8⟩
theorem cell2081_ok : cell2081.linearCheck = true ∨ cell2081.check = true :=
  Or.inr (by decide +kernel)

def cell2082 : QuadraticCell :=
  ⟨48, ![0, 16, 17, 45, 45], ![6, 198, 210, 546, 546], 6544985/10^8, 285954127/10^8⟩
theorem cell2082_ok : cell2082.linearCheck = true ∨ cell2082.check = true :=
  Or.inl (by decide +kernel)

def cell2083 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 20, 25], ![6, 198, 222, 246, 306], 6544985/10^8, 215911514/10^8⟩
theorem cell2083_ok : cell2083.linearCheck = true ∨ cell2083.check = true :=
  Or.inr (by decide +kernel)

def cell2084 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 21, 24], ![6, 198, 222, 258, 294], 6544985/10^8, 220400479/10^8⟩
theorem cell2084_ok : cell2084.linearCheck = true ∨ cell2084.check = true :=
  Or.inr (by decide +kernel)

def cell2085 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 21, 25], ![6, 198, 222, 258, 306], 6544985/10^8, 208850726/10^8⟩
theorem cell2085_ok : cell2085.linearCheck = true ∨ cell2085.check = true :=
  Or.inl (by decide +kernel)

def cell2086 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 22, 23], ![6, 198, 222, 270, 282], 6544985/10^8, 222708099/10^8⟩
theorem cell2086_ok : cell2086.linearCheck = true ∨ cell2086.check = true :=
  Or.inr (by decide +kernel)

def cell2087 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 22, 24], ![6, 198, 222, 270, 294], 6544985/10^8, 212172699/10^8⟩
theorem cell2087_ok : cell2087.linearCheck = true ∨ cell2087.check = true :=
  Or.inl (by decide +kernel)

def cell2088 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 22, 25], ![6, 198, 222, 270, 306], 6544985/10^8, 200936969/10^8⟩
theorem cell2088_ok : cell2088.linearCheck = true ∨ cell2088.check = true :=
  Or.inl (by decide +kernel)

def cell2089 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 23, 23], ![6, 198, 222, 282, 282], 6544985/10^8, 213302129/10^8⟩
theorem cell2089_ok : cell2089.linearCheck = true ∨ cell2089.check = true :=
  Or.inr (by decide +kernel)

def cell2090 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 23, 24], ![6, 198, 222, 282, 294], 6544985/10^8, 203114334/10^8⟩
theorem cell2090_ok : cell2090.linearCheck = true ∨ cell2090.check = true :=
  Or.inl (by decide +kernel)

def cell2091 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 23, 25], ![6, 198, 222, 282, 306], 6544985/10^8, 192209234/10^8⟩
theorem cell2091_ok : cell2091.linearCheck = true ∨ cell2091.check = true :=
  Or.inl (by decide +kernel)

def cell2092 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 40, 42], ![6, 198, 222, 486, 510], 6544985/10^8, 199892918/10^8⟩
theorem cell2092_ok : cell2092.linearCheck = true ∨ cell2092.check = true :=
  Or.inl (by decide +kernel)

def cell2093 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 40, 43], ![6, 198, 222, 486, 522], 6544985/10^8, 208436581/10^8⟩
theorem cell2093_ok : cell2093.linearCheck = true ∨ cell2093.check = true :=
  Or.inl (by decide +kernel)

def cell2094 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 40, 44], ![6, 198, 222, 486, 534], 6544985/10^8, 216142761/10^8⟩
theorem cell2094_ok : cell2094.linearCheck = true ∨ cell2094.check = true :=
  Or.inr (by decide +kernel)

def cell2095 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 41, 42], ![6, 198, 222, 498, 510], 6544985/10^8, 210663290/10^8⟩
theorem cell2095_ok : cell2095.linearCheck = true ∨ cell2095.check = true :=
  Or.inl (by decide +kernel)

def cell2096 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 41, 43], ![6, 198, 222, 498, 522], 6544985/10^8, 219540878/10^8⟩
theorem cell2096_ok : cell2096.linearCheck = true ∨ cell2096.check = true :=
  Or.inr (by decide +kernel)

def cell2097 : QuadraticCell :=
  ⟨48, ![0, 16, 18, 42, 42], ![6, 198, 222, 510, 510], 6544985/10^8, 220694788/10^8⟩
theorem cell2097_ok : cell2097.linearCheck = true ∨ cell2097.check = true :=
  Or.inr (by decide +kernel)

def cell2098 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 20, 24], ![6, 198, 234, 246, 294], 6544985/10^8, 223492157/10^8⟩
theorem cell2098_ok : cell2098.linearCheck = true ∨ cell2098.check = true :=
  Or.inr (by decide +kernel)

def cell2099 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 20, 25], ![6, 198, 234, 246, 306], 6544985/10^8, 211982584/10^8⟩
theorem cell2099_ok : cell2099.linearCheck = true ∨ cell2099.check = true :=
  Or.inl (by decide +kernel)

def cell2100 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 21, 24], ![6, 198, 234, 258, 294], 6544985/10^8, 216757409/10^8⟩
theorem cell2100_ok : cell2100.linearCheck = true ∨ cell2100.check = true :=
  Or.inr (by decide +kernel)

def cell2101 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 21, 25], ![6, 198, 234, 258, 306], 6544985/10^8, 205591841/10^8⟩
theorem cell2101_ok : cell2101.linearCheck = true ∨ cell2101.check = true :=
  Or.inl (by decide +kernel)

def cell2102 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 22, 23], ![6, 198, 234, 270, 282], 6544985/10^8, 219205309/10^8⟩
theorem cell2102_ok : cell2102.linearCheck = true ∨ cell2102.check = true :=
  Or.inr (by decide +kernel)

def cell2103 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 22, 24], ![6, 198, 234, 270, 294], 6544985/10^8, 209143047/10^8⟩
theorem cell2103_ok : cell2103.linearCheck = true ∨ cell2103.check = true :=
  Or.inl (by decide +kernel)

def cell2104 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 22, 25], ![6, 198, 234, 270, 306], 6544985/10^8, 198346166/10^8⟩
theorem cell2104_ok : cell2104.linearCheck = true ∨ cell2104.check = true :=
  Or.inl (by decide +kernel)

def cell2105 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 23, 23], ![6, 198, 234, 282, 282], 6544985/10^8, 210347872/10^8⟩
theorem cell2105_ok : cell2105.linearCheck = true ∨ cell2105.check = true :=
  Or.inl (by decide +kernel)

def cell2106 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 23, 24], ![6, 198, 234, 282, 294], 6544985/10^8, 200687199/10^8⟩
theorem cell2106_ok : cell2106.linearCheck = true ∨ cell2106.check = true :=
  Or.inl (by decide +kernel)

def cell2107 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 23, 25], ![6, 198, 234, 282, 306], 6544985/10^8, 190279490/10^8⟩
theorem cell2107_ok : cell2107.linearCheck = true ∨ cell2107.check = true :=
  Or.inl (by decide +kernel)

def cell2108 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 40, 42], ![6, 198, 234, 486, 510], 6544985/10^8, 191861289/10^8⟩
theorem cell2108_ok : cell2108.linearCheck = true ∨ cell2108.check = true :=
  Or.inl (by decide +kernel)

def cell2109 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 40, 43], ![6, 198, 234, 486, 522], 6544985/10^8, 199892918/10^8⟩
theorem cell2109_ok : cell2109.linearCheck = true ∨ cell2109.check = true :=
  Or.inl (by decide +kernel)

def cell2110 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 40, 44], ![6, 198, 234, 486, 534], 6544985/10^8, 207098492/10^8⟩
theorem cell2110_ok : cell2110.linearCheck = true ∨ cell2110.check = true :=
  Or.inl (by decide +kernel)

def cell2111 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 40, 45], ![6, 198, 234, 486, 546], 6544985/10^8, 213444129/10^8⟩
theorem cell2111_ok : cell2111.linearCheck = true ∨ cell2111.check = true :=
  Or.inr (by decide +kernel)

def cell2112 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 40, 46], ![6, 198, 234, 486, 558], 6544985/10^8, 218900322/10^8⟩
theorem cell2112_ok : cell2112.linearCheck = true ∨ cell2112.check = true :=
  Or.inr (by decide +kernel)

def cell2113 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 41, 42], ![6, 198, 234, 498, 510], 6544985/10^8, 202242558/10^8⟩
theorem cell2113_ok : cell2113.linearCheck = true ∨ cell2113.check = true :=
  Or.inl (by decide +kernel)

def cell2114 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 41, 43], ![6, 198, 234, 498, 522], 6544985/10^8, 210663290/10^8⟩
theorem cell2114_ok : cell2114.linearCheck = true ∨ cell2114.check = true :=
  Or.inl (by decide +kernel)

def cell2115 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 41, 44], ![6, 198, 234, 498, 534], 6544985/10^8, 218237910/10^8⟩
theorem cell2115_ok : cell2115.linearCheck = true ∨ cell2115.check = true :=
  Or.inr (by decide +kernel)

def cell2116 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 42, 42], ![6, 198, 234, 510, 510], 6544985/10^8, 211872466/10^8⟩
theorem cell2116_ok : cell2116.linearCheck = true ∨ cell2116.check = true :=
  Or.inl (by decide +kernel)

def cell2117 : QuadraticCell :=
  ⟨48, ![0, 16, 19, 42, 43], ![6, 198, 234, 510, 522], 6544985/10^8, 220694788/10^8⟩
theorem cell2117_ok : cell2117.linearCheck = true ∨ cell2117.check = true :=
  Or.inr (by decide +kernel)

def cell2118 : QuadraticCell :=
  ⟨48, ![0, 16, 20, 42, 42], ![6, 198, 246, 510, 510], 6544985/10^8, 204919782/10^8⟩
theorem cell2118_ok : cell2118.linearCheck = true ∨ cell2118.check = true :=
  Or.inl (by decide +kernel)

def cell2119 : QuadraticCell :=
  ⟨48, ![0, 16, 20, 42, 43], ![6, 198, 246, 510, 522], 6544985/10^8, 213234815/10^8⟩
theorem cell2119_ok : cell2119.linearCheck = true ∨ cell2119.check = true :=
  Or.inr (by decide +kernel)

def cell2120 : QuadraticCell :=
  ⟨48, ![0, 16, 20, 42, 44], ![6, 198, 246, 510, 534], 6544985/10^8, 220694788/10^8⟩
theorem cell2120_ok : cell2120.linearCheck = true ∨ cell2120.check = true :=
  Or.inr (by decide +kernel)

def cell2121 : QuadraticCell :=
  ⟨48, ![0, 16, 20, 43, 43], ![6, 198, 246, 522, 522], 6544985/10^8, 222009598/10^8⟩
theorem cell2121_ok : cell2121.linearCheck = true ∨ cell2121.check = true :=
  Or.inr (by decide +kernel)

def cell2122 : QuadraticCell :=
  ⟨48, ![0, 16, 21, 42, 42], ![6, 198, 258, 510, 510], 6544985/10^8, 200155682/10^8⟩
theorem cell2122_ok : cell2122.linearCheck = true ∨ cell2122.check = true :=
  Or.inl (by decide +kernel)

def cell2123 : QuadraticCell :=
  ⟨48, ![0, 16, 21, 42, 43], ![6, 198, 258, 510, 522], 6544985/10^8, 207867076/10^8⟩
theorem cell2123_ok : cell2123.linearCheck = true ∨ cell2123.check = true :=
  Or.inl (by decide +kernel)

def cell2124 : QuadraticCell :=
  ⟨48, ![0, 16, 21, 42, 44], ![6, 198, 258, 510, 534], 6544985/10^8, 214724350/10^8⟩
theorem cell2124_ok : cell2124.linearCheck = true ∨ cell2124.check = true :=
  Or.inr (by decide +kernel)

def cell2125 : QuadraticCell :=
  ⟨48, ![0, 16, 21, 42, 45], ![6, 198, 258, 510, 546], 6544985/10^8, 220694788/10^8⟩
theorem cell2125_ok : cell2125.linearCheck = true ∨ cell2125.check = true :=
  Or.inr (by decide +kernel)

def cell2126 : QuadraticCell :=
  ⟨48, ![0, 16, 21, 43, 43], ![6, 198, 258, 522, 522], 6544985/10^8, 216095699/10^8⟩
theorem cell2126_ok : cell2126.linearCheck = true ∨ cell2126.check = true :=
  Or.inr (by decide +kernel)

def cell2127 : QuadraticCell :=
  ⟨48, ![0, 16, 21, 43, 44], ![6, 198, 258, 522, 534], 6544985/10^8, 223460185/10^8⟩
theorem cell2127_ok : cell2127.linearCheck = true ∨ cell2127.check = true :=
  Or.inr (by decide +kernel)

def cell2128 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 18, 20], ![6, 210, 210, 222, 246], 6544985/10^8, 284125830/10^8⟩
theorem cell2128_ok : cell2128.linearCheck = true ∨ cell2128.check = true :=
  Or.inl (by decide +kernel)

def cell2129 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 18, 21], ![6, 210, 210, 222, 258], 6544985/10^8, 274616399/10^8⟩
theorem cell2129_ok : cell2129.linearCheck = true ∨ cell2129.check = true :=
  Or.inr (by decide +kernel)

def cell2130 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 19, 20], ![6, 210, 210, 234, 246], 6544985/10^8, 277307733/10^8⟩
theorem cell2130_ok : cell2130.linearCheck = true ∨ cell2130.check = true :=
  Or.inr (by decide +kernel)

def cell2131 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 19, 21], ![6, 210, 210, 234, 258], 6544985/10^8, 268173084/10^8⟩
theorem cell2131_ok : cell2131.linearCheck = true ∨ cell2131.check = true :=
  Or.inr (by decide +kernel)

def cell2132 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 19, 25], ![6, 210, 210, 234, 306], 6544985/10^8, 223765494/10^8⟩
theorem cell2132_ok : cell2132.linearCheck = true ∨ cell2132.check = true :=
  Or.inr (by decide +kernel)

def cell2133 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 20, 20], ![6, 210, 210, 246, 246], 6544985/10^8, 269494576/10^8⟩
theorem cell2133_ok : cell2133.linearCheck = true ∨ cell2133.check = true :=
  Or.inr (by decide +kernel)

def cell2134 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 20, 25], ![6, 210, 210, 246, 306], 6544985/10^8, 217606461/10^8⟩
theorem cell2134_ok : cell2134.linearCheck = true ∨ cell2134.check = true :=
  Or.inr (by decide +kernel)

def cell2135 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 21, 24], ![6, 210, 210, 258, 294], 6544985/10^8, 222100387/10^8⟩
theorem cell2135_ok : cell2135.linearCheck = true ∨ cell2135.check = true :=
  Or.inr (by decide +kernel)

def cell2136 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 21, 25], ![6, 210, 210, 258, 306], 6544985/10^8, 210555498/10^8⟩
theorem cell2136_ok : cell2136.linearCheck = true ∨ cell2136.check = true :=
  Or.inl (by decide +kernel)

def cell2137 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 22, 23], ![6, 210, 210, 270, 282], 6544985/10^8, 224410101/10^8⟩
theorem cell2137_ok : cell2137.linearCheck = true ∨ cell2137.check = true :=
  Or.inr (by decide +kernel)

def cell2138 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 22, 24], ![6, 210, 210, 270, 294], 6544985/10^8, 213879863/10^8⟩
theorem cell2138_ok : cell2138.linearCheck = true ∨ cell2138.check = true :=
  Or.inr (by decide +kernel)

def cell2139 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 22, 25], ![6, 210, 210, 270, 306], 6544985/10^8, 202646956/10^8⟩
theorem cell2139_ok : cell2139.linearCheck = true ∨ cell2139.check = true :=
  Or.inl (by decide +kernel)

def cell2140 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 23, 23], ![6, 210, 210, 282, 282], 6544985/10^8, 215009954/10^8⟩
theorem cell2140_ok : cell2140.linearCheck = true ∨ cell2140.check = true :=
  Or.inr (by decide +kernel)

def cell2141 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 23, 24], ![6, 210, 210, 282, 294], 6544985/10^8, 204824951/10^8⟩
theorem cell2141_ok : cell2141.linearCheck = true ∨ cell2141.check = true :=
  Or.inl (by decide +kernel)

def cell2142 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 23, 25], ![6, 210, 210, 282, 306], 6544985/10^8, 193920083/10^8⟩
theorem cell2142_ok : cell2142.linearCheck = true ∨ cell2142.check = true :=
  Or.inl (by decide +kernel)

def cell2143 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 38, 42], ![6, 210, 210, 462, 510], 6544985/10^8, 175284121/10^8⟩
theorem cell2143_ok : cell2143.linearCheck = true ∨ cell2143.check = true :=
  Or.inl (by decide +kernel)

def cell2144 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 38, 43], ![6, 210, 210, 462, 522], 6544985/10^8, 183328585/10^8⟩
theorem cell2144_ok : cell2144.linearCheck = true ∨ cell2144.check = true :=
  Or.inl (by decide +kernel)

def cell2145 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 38, 44], ![6, 210, 210, 462, 534], 6544985/10^8, 190598517/10^8⟩
theorem cell2145_ok : cell2145.linearCheck = true ∨ cell2145.check = true :=
  Or.inl (by decide +kernel)

def cell2146 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 38, 45], ![6, 210, 210, 462, 546], 6544985/10^8, 197061623/10^8⟩
theorem cell2146_ok : cell2146.linearCheck = true ∨ cell2146.check = true :=
  Or.inl (by decide +kernel)

def cell2147 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 39, 42], ![6, 210, 210, 474, 510], 6544985/10^8, 187333995/10^8⟩
theorem cell2147_ok : cell2147.linearCheck = true ∨ cell2147.check = true :=
  Or.inl (by decide +kernel)

def cell2148 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 39, 43], ![6, 210, 210, 474, 522], 6544985/10^8, 195640568/10^8⟩
theorem cell2148_ok : cell2148.linearCheck = true ∨ cell2148.check = true :=
  Or.inl (by decide +kernel)

def cell2149 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 39, 44], ![6, 210, 210, 474, 534], 6544985/10^8, 203138244/10^8⟩
theorem cell2149_ok : cell2149.linearCheck = true ∨ cell2149.check = true :=
  Or.inl (by decide +kernel)

def cell2150 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 39, 45], ![6, 210, 210, 474, 546], 6544985/10^8, 209791827/10^8⟩
theorem cell2150_ok : cell2150.linearCheck = true ∨ cell2150.check = true :=
  Or.inl (by decide +kernel)

def cell2151 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 40, 40], ![6, 210, 210, 486, 486], 6544985/10^8, 179276626/10^8⟩
theorem cell2151_ok : cell2151.linearCheck = true ∨ cell2151.check = true :=
  Or.inl (by decide +kernel)

def cell2152 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 40, 41], ![6, 210, 210, 486, 498], 6544985/10^8, 189413676/10^8⟩
theorem cell2152_ok : cell2152.linearCheck = true ∨ cell2152.check = true :=
  Or.inl (by decide +kernel)

def cell2153 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 40, 42], ![6, 210, 210, 486, 510], 6544985/10^8, 198811852/10^8⟩
theorem cell2153_ok : cell2153.linearCheck = true ∨ cell2153.check = true :=
  Or.inl (by decide +kernel)

def cell2154 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 40, 43], ![6, 210, 210, 486, 522], 6544985/10^8, 207421106/10^8⟩
theorem cell2154_ok : cell2154.linearCheck = true ∨ cell2154.check = true :=
  Or.inl (by decide +kernel)

def cell2155 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 40, 44], ![6, 210, 210, 486, 534], 6544985/10^8, 215197091/10^8⟩
theorem cell2155_ok : cell2155.linearCheck = true ∨ cell2155.check = true :=
  Or.inr (by decide +kernel)

def cell2156 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 41, 41], ![6, 210, 210, 498, 498], 6544985/10^8, 199892918/10^8⟩
theorem cell2156_ok : cell2156.linearCheck = true ∨ cell2156.check = true :=
  Or.inl (by decide +kernel)

def cell2157 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 41, 42], ![6, 210, 210, 498, 510], 6544985/10^8, 209630790/10^8⟩
theorem cell2157_ok : cell2157.linearCheck = true ∨ cell2157.check = true :=
  Or.inl (by decide +kernel)

def cell2158 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 41, 43], ![6, 210, 210, 498, 522], 6544985/10^8, 218570300/10^8⟩
theorem cell2158_ok : cell2158.linearCheck = true ∨ cell2158.check = true :=
  Or.inr (by decide +kernel)

def cell2159 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 42, 42], ![6, 210, 210, 510, 510], 6544985/10^8, 219716097/10^8⟩
theorem cell2159_ok : cell2159.linearCheck = true ∨ cell2159.check = true :=
  Or.inr (by decide +kernel)

def cell2160 : QuadraticCell :=
  ⟨48, ![0, 17, 17, 45, 45], ![6, 210, 210, 546, 546], 6544985/10^8, 273465249/10^8⟩
theorem cell2160_ok : cell2160.linearCheck = true ∨ cell2160.check = true :=
  Or.inr (by decide +kernel)

def cell2161 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 20, 25], ![6, 210, 222, 246, 306], 6544985/10^8, 215362106/10^8⟩
theorem cell2161_ok : cell2161.linearCheck = true ∨ cell2161.check = true :=
  Or.inr (by decide +kernel)

def cell2162 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 21, 24], ![6, 210, 222, 258, 294], 6544985/10^8, 220146955/10^8⟩
theorem cell2162_ok : cell2162.linearCheck = true ∨ cell2162.check = true :=
  Or.inr (by decide +kernel)

def cell2163 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 21, 25], ![6, 210, 222, 258, 306], 6544985/10^8, 208992917/10^8⟩
theorem cell2163_ok : cell2163.linearCheck = true ∨ cell2163.check = true :=
  Or.inl (by decide +kernel)

def cell2164 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 22, 23], ![6, 210, 222, 270, 282], 6544985/10^8, 222599138/10^8⟩
theorem cell2164_ok : cell2164.linearCheck = true ∨ cell2164.check = true :=
  Or.inr (by decide +kernel)

def cell2165 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 22, 24], ![6, 210, 222, 270, 294], 6544985/10^8, 212548946/10^8⟩
theorem cell2165_ok : cell2165.linearCheck = true ∨ cell2165.check = true :=
  Or.inr (by decide +kernel)

def cell2166 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 22, 25], ![6, 210, 222, 270, 306], 6544985/10^8, 201758690/10^8⟩
theorem cell2166_ok : cell2166.linearCheck = true ∨ cell2166.check = true :=
  Or.inl (by decide +kernel)

def cell2167 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 23, 23], ![6, 210, 222, 282, 282], 6544985/10^8, 213755124/10^8⟩
theorem cell2167_ok : cell2167.linearCheck = true ∨ cell2167.check = true :=
  Or.inr (by decide +kernel)

def cell2168 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 23, 24], ![6, 210, 222, 282, 294], 6544985/10^8, 204100978/10^8⟩
theorem cell2168_ok : cell2168.linearCheck = true ∨ cell2168.check = true :=
  Or.inl (by decide +kernel)

def cell2169 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 23, 25], ![6, 210, 222, 282, 306], 6544985/10^8, 193693750/10^8⟩
theorem cell2169_ok : cell2169.linearCheck = true ∨ cell2169.check = true :=
  Or.inl (by decide +kernel)

def cell2170 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 40, 42], ![6, 210, 222, 486, 510], 6544985/10^8, 189413676/10^8⟩
theorem cell2170_ok : cell2170.linearCheck = true ∨ cell2170.check = true :=
  Or.inl (by decide +kernel)

def cell2171 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 40, 43], ![6, 210, 222, 486, 522], 6544985/10^8, 197574354/10^8⟩
theorem cell2171_ok : cell2171.linearCheck = true ∨ cell2171.check = true :=
  Or.inl (by decide +kernel)

def cell2172 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 40, 44], ![6, 210, 222, 486, 534], 6544985/10^8, 204917919/10^8⟩
theorem cell2172_ok : cell2172.linearCheck = true ∨ cell2172.check = true :=
  Or.inl (by decide +kernel)

def cell2173 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 40, 45], ![6, 210, 222, 486, 546], 6544985/10^8, 211409912/10^8⟩
theorem cell2173_ok : cell2173.linearCheck = true ∨ cell2173.check = true :=
  Or.inl (by decide +kernel)

def cell2174 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 40, 46], ![6, 210, 222, 486, 558], 6544985/10^8, 217020212/10^8⟩
theorem cell2174_ok : cell2174.linearCheck = true ∨ cell2174.check = true :=
  Or.inr (by decide +kernel)

def cell2175 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 41, 42], ![6, 210, 222, 498, 510], 6544985/10^8, 199892918/10^8⟩
theorem cell2175_ok : cell2175.linearCheck = true ∨ cell2175.check = true :=
  Or.inl (by decide +kernel)

def cell2176 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 41, 43], ![6, 210, 222, 498, 522], 6544985/10^8, 208436581/10^8⟩
theorem cell2176_ok : cell2176.linearCheck = true ∨ cell2176.check = true :=
  Or.inl (by decide +kernel)

def cell2177 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 41, 44], ![6, 210, 222, 498, 534], 6544985/10^8, 216142761/10^8⟩
theorem cell2177_ok : cell2177.linearCheck = true ∨ cell2177.check = true :=
  Or.inr (by decide +kernel)

def cell2178 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 42, 42], ![6, 210, 222, 510, 510], 6544985/10^8, 209630790/10^8⟩
theorem cell2178_ok : cell2178.linearCheck = true ∨ cell2178.check = true :=
  Or.inl (by decide +kernel)

def cell2179 : QuadraticCell :=
  ⟨48, ![0, 17, 18, 42, 43], ![6, 210, 222, 510, 522], 6544985/10^8, 218570300/10^8⟩
theorem cell2179_ok : cell2179.linearCheck = true ∨ cell2179.check = true :=
  Or.inr (by decide +kernel)

def cell2180 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 20, 24], ![6, 210, 234, 246, 294], 6544985/10^8, 223318699/10^8⟩
theorem cell2180_ok : cell2180.linearCheck = true ∨ cell2180.check = true :=
  Or.inr (by decide +kernel)

def cell2181 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 20, 25], ![6, 210, 234, 246, 306], 6544985/10^8, 212203242/10^8⟩
theorem cell2181_ok : cell2181.linearCheck = true ∨ cell2181.check = true :=
  Or.inl (by decide +kernel)

def cell2182 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 21, 24], ![6, 210, 234, 258, 294], 6544985/10^8, 217261664/10^8⟩
theorem cell2182_ok : cell2182.linearCheck = true ∨ cell2182.check = true :=
  Or.inr (by decide +kernel)

def cell2183 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 21, 25], ![6, 210, 234, 258, 306], 6544985/10^8, 206538045/10^8⟩
theorem cell2183_ok : cell2183.linearCheck = true ∨ cell2183.check = true :=
  Or.inl (by decide +kernel)

def cell2184 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 22, 23], ![6, 210, 234, 270, 282], 6544985/10^8, 219847656/10^8⟩
theorem cell2184_ok : cell2184.linearCheck = true ∨ cell2184.check = true :=
  Or.inr (by decide +kernel)

def cell2185 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 22, 24], ![6, 210, 234, 270, 294], 6544985/10^8, 210312054/10^8⟩
theorem cell2185_ok : cell2185.linearCheck = true ∨ cell2185.check = true :=
  Or.inl (by decide +kernel)

def cell2186 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 22, 25], ![6, 210, 234, 270, 306], 6544985/10^8, 200006625/10^8⟩
theorem cell2186_ok : cell2186.linearCheck = true ∨ cell2186.check = true :=
  Or.inl (by decide +kernel)

def cell2187 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 23, 23], ![6, 210, 234, 282, 282], 6544985/10^8, 211589762/10^8⟩
theorem cell2187_ok : cell2187.linearCheck = true ∨ cell2187.check = true :=
  Or.inl (by decide +kernel)

def cell2188 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 23, 24], ![6, 210, 234, 282, 294], 6544985/10^8, 202503515/10^8⟩
theorem cell2188_ok : cell2188.linearCheck = true ∨ cell2188.check = true :=
  Or.inl (by decide +kernel)

def cell2189 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 23, 25], ![6, 210, 234, 282, 306], 6544985/10^8, 192638804/10^8⟩
theorem cell2189_ok : cell2189.linearCheck = true ∨ cell2189.check = true :=
  Or.inl (by decide +kernel)

def cell2190 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 40, 42], ![6, 210, 234, 486, 510], 6544985/10^8, 181828660/10^8⟩
theorem cell2190_ok : cell2190.linearCheck = true ∨ cell2190.check = true :=
  Or.inl (by decide +kernel)

def cell2191 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 40, 43], ![6, 210, 234, 486, 522], 6544985/10^8, 189413676/10^8⟩
theorem cell2191_ok : cell2191.linearCheck = true ∨ cell2191.check = true :=
  Or.inl (by decide +kernel)

def cell2192 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 40, 44], ![6, 210, 234, 486, 534], 6544985/10^8, 196198855/10^8⟩
theorem cell2192_ok : cell2192.linearCheck = true ∨ cell2192.check = true :=
  Or.inl (by decide +kernel)

def cell2193 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 40, 45], ![6, 210, 234, 486, 546], 6544985/10^8, 202154008/10^8⟩
theorem cell2193_ok : cell2193.linearCheck = true ∨ cell2193.check = true :=
  Or.inl (by decide +kernel)

def cell2194 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 40, 46], ![6, 210, 234, 486, 558], 6544985/10^8, 207252764/10^8⟩
theorem cell2194_ok : cell2194.linearCheck = true ∨ cell2194.check = true :=
  Or.inl (by decide +kernel)

def cell2195 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 41, 42], ![6, 210, 234, 498, 510], 6544985/10^8, 191861289/10^8⟩
theorem cell2195_ok : cell2195.linearCheck = true ∨ cell2195.check = true :=
  Or.inl (by decide +kernel)

def cell2196 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 41, 43], ![6, 210, 234, 498, 522], 6544985/10^8, 199892918/10^8⟩
theorem cell2196_ok : cell2196.linearCheck = true ∨ cell2196.check = true :=
  Or.inl (by decide +kernel)

def cell2197 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 41, 44], ![6, 210, 234, 498, 534], 6544985/10^8, 207098492/10^8⟩
theorem cell2197_ok : cell2197.linearCheck = true ∨ cell2197.check = true :=
  Or.inl (by decide +kernel)

def cell2198 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 41, 45], ![6, 210, 234, 498, 546], 6544985/10^8, 213444129/10^8⟩
theorem cell2198_ok : cell2198.linearCheck = true ∨ cell2198.check = true :=
  Or.inr (by decide +kernel)

def cell2199 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 41, 46], ![6, 210, 234, 498, 558], 6544985/10^8, 218900322/10^8⟩
theorem cell2199_ok : cell2199.linearCheck = true ∨ cell2199.check = true :=
  Or.inr (by decide +kernel)

def cell2200 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 42, 42], ![6, 210, 234, 510, 510], 6544985/10^8, 201145136/10^8⟩
theorem cell2200_ok : cell2200.linearCheck = true ∨ cell2200.check = true :=
  Or.inl (by decide +kernel)

def cell2201 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 42, 43], ![6, 210, 234, 510, 522], 6544985/10^8, 209630790/10^8⟩
theorem cell2201_ok : cell2201.linearCheck = true ∨ cell2201.check = true :=
  Or.inl (by decide +kernel)

def cell2202 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 42, 44], ![6, 210, 234, 510, 534], 6544985/10^8, 217274527/10^8⟩
theorem cell2202_ok : cell2202.linearCheck = true ∨ cell2202.check = true :=
  Or.inr (by decide +kernel)

def cell2203 : QuadraticCell :=
  ⟨48, ![0, 17, 19, 43, 43], ![6, 210, 234, 522, 522], 6544985/10^8, 218570300/10^8⟩
theorem cell2203_ok : cell2203.linearCheck = true ∨ cell2203.check = true :=
  Or.inr (by decide +kernel)

def cell2204 : QuadraticCell :=
  ⟨48, ![0, 17, 20, 42, 42], ![6, 210, 246, 510, 510], 6544985/10^8, 194621935/10^8⟩
theorem cell2204_ok : cell2204.linearCheck = true ∨ cell2204.check = true :=
  Or.inl (by decide +kernel)

def cell2205 : QuadraticCell :=
  ⟨48, ![0, 17, 20, 42, 43], ![6, 210, 246, 510, 522], 6544985/10^8, 202544123/10^8⟩
theorem cell2205_ok : cell2205.linearCheck = true ∨ cell2205.check = true :=
  Or.inl (by decide +kernel)

def cell2206 : QuadraticCell :=
  ⟨48, ![0, 17, 20, 42, 44], ![6, 210, 246, 510, 534], 6544985/10^8, 209630790/10^8⟩
theorem cell2206_ok : cell2206.linearCheck = true ∨ cell2206.check = true :=
  Or.inl (by decide +kernel)

def cell2207 : QuadraticCell :=
  ⟨48, ![0, 17, 20, 42, 45], ![6, 210, 246, 510, 546], 6544985/10^8, 215848461/10^8⟩
theorem cell2207_ok : cell2207.linearCheck = true ∨ cell2207.check = true :=
  Or.inr (by decide +kernel)

def cell2208 : QuadraticCell :=
  ⟨48, ![0, 17, 20, 43, 43], ![6, 210, 246, 522, 522], 6544985/10^8, 210980453/10^8⟩
theorem cell2208_ok : cell2208.linearCheck = true ∨ cell2208.check = true :=
  Or.inl (by decide +kernel)

def cell2209 : QuadraticCell :=
  ⟨48, ![0, 17, 20, 43, 44], ![6, 210, 246, 522, 534], 6544985/10^8, 218570300/10^8⟩
theorem cell2209_ok : cell2209.linearCheck = true ∨ cell2209.check = true :=
  Or.inr (by decide +kernel)

def cell2210 : QuadraticCell :=
  ⟨48, ![0, 17, 21, 42, 42], ![6, 210, 258, 510, 510], 6544985/10^8, 190379191/10^8⟩
theorem cell2210_ok : cell2210.linearCheck = true ∨ cell2210.check = true :=
  Or.inl (by decide +kernel)

def cell2211 : QuadraticCell :=
  ⟨48, ![0, 17, 21, 42, 43], ![6, 210, 258, 510, 522], 6544985/10^8, 197636321/10^8⟩
theorem cell2211_ok : cell2211.linearCheck = true ∨ cell2211.check = true :=
  Or.inl (by decide +kernel)

def cell2212 : QuadraticCell :=
  ⟨48, ![0, 17, 21, 42, 44], ![6, 210, 258, 510, 534], 6544985/10^8, 204063186/10^8⟩
theorem cell2212_ok : cell2212.linearCheck = true ∨ cell2212.check = true :=
  Or.inl (by decide +kernel)

def cell2213 : QuadraticCell :=
  ⟨48, ![0, 17, 21, 42, 45], ![6, 210, 258, 510, 546], 6544985/10^8, 209630790/10^8⟩
theorem cell2213_ok : cell2213.linearCheck = true ∨ cell2213.check = true :=
  Or.inl (by decide +kernel)

def cell2214 : QuadraticCell :=
  ⟨48, ![0, 17, 21, 43, 43], ![6, 210, 258, 522, 522], 6544985/10^8, 205470679/10^8⟩
theorem cell2214_ok : cell2214.linearCheck = true ∨ cell2214.check = true :=
  Or.inl (by decide +kernel)

def cell2215 : QuadraticCell :=
  ⟨48, ![0, 17, 21, 43, 44], ![6, 210, 258, 522, 534], 6544985/10^8, 212459752/10^8⟩
theorem cell2215_ok : cell2215.linearCheck = true ∨ cell2215.check = true :=
  Or.inr (by decide +kernel)

def cell2216 : QuadraticCell :=
  ⟨48, ![0, 17, 21, 43, 45], ![6, 210, 258, 522, 546], 6544985/10^8, 218570300/10^8⟩
theorem cell2216_ok : cell2216.linearCheck = true ∨ cell2216.check = true :=
  Or.inr (by decide +kernel)

def cell2217 : QuadraticCell :=
  ⟨48, ![0, 18, 18, 20, 24], ![6, 222, 222, 246, 294], 6544985/10^8, 225002192/10^8⟩
theorem cell2217_ok : cell2217.linearCheck = true ∨ cell2217.check = true :=
  Or.inr (by decide +kernel)

def cell2218 : QuadraticCell :=
  ⟨48, ![0, 18, 18, 20, 25], ![6, 222, 222, 246, 306], 6544985/10^8, 213895552/10^8⟩
theorem cell2218_ok : cell2218.linearCheck = true ∨ cell2218.check = true :=
  Or.inr (by decide +kernel)

def cell2219 : QuadraticCell :=
  ⟨48, ![0, 18, 18, 21, 24], ![6, 222, 222, 258, 294], 6544985/10^8, 218958871/10^8⟩
theorem cell2219_ok : cell2219.linearCheck = true ∨ cell2219.check = true :=
  Or.inr (by decide +kernel)

def cell2220 : QuadraticCell :=
  ⟨48, ![0, 18, 18, 21, 25], ![6, 222, 222, 258, 306], 6544985/10^8, 208241846/10^8⟩
theorem cell2220_ok : cell2220.linearCheck = true ∨ cell2220.check = true :=
  Or.inl (by decide +kernel)

def cell2221 : QuadraticCell :=
  ⟨48, ![0, 18, 18, 22, 23], ![6, 222, 222, 270, 282], 6544985/10^8, 221546981/10^8⟩
theorem cell2221_ok : cell2221.linearCheck = true ∨ cell2221.check = true :=
  Or.inr (by decide +kernel)

def cell2222 : QuadraticCell :=
  ⟨48, ![0, 18, 18, 22, 24], ![6, 222, 222, 270, 294], 6544985/10^8, 212018204/10^8⟩
theorem cell2222_ok : cell2222.linearCheck = true ∨ cell2222.check = true :=
  Or.inl (by decide +kernel)

def cell2223 : QuadraticCell :=
  ⟨48, ![0, 18, 18, 22, 25], ![6, 222, 222, 270, 306], 6544985/10^8, 201716520/10^8⟩
theorem cell2223_ok : cell2223.linearCheck = true ∨ cell2223.check = true :=
  Or.inl (by decide +kernel)

def cell2224 : QuadraticCell :=
  ⟨48, ![0, 18, 18, 23, 23], ![6, 222, 222, 282, 282], 6544985/10^8, 213296581/10^8⟩
theorem cell2224_ok : cell2224.linearCheck = true ∨ cell2224.check = true :=
  Or.inr (by decide +kernel)

def cell2225 : QuadraticCell :=
  ⟨48, ![0, 18, 18, 23, 24], ![6, 222, 222, 282, 294], 6544985/10^8, 204214014/10^8⟩
theorem cell2225_ok : cell2225.linearCheck = true ∨ cell2225.check = true :=
  Or.inl (by decide +kernel)

def cell2226 : QuadraticCell :=
  ⟨48, ![0, 18, 18, 23, 25], ![6, 222, 222, 282, 306], 6544985/10^8, 194349542/10^8⟩
theorem cell2226_ok : cell2226.linearCheck = true ∨ cell2226.check = true :=
  Or.inl (by decide +kernel)

def cell2227 : QuadraticCell :=
  ⟨48, ![0, 18, 18, 42, 44], ![6, 222, 222, 510, 534], 6544985/10^8, 216142761/10^8⟩
theorem cell2227_ok : cell2227.linearCheck = true ∨ cell2227.check = true :=
  Or.inr (by decide +kernel)

def cell2228 : QuadraticCell :=
  ⟨48, ![0, 18, 18, 42, 45], ![6, 222, 222, 510, 546], 6544985/10^8, 222972755/10^8⟩
theorem cell2228_ok : cell2228.linearCheck = true ∨ cell2228.check = true :=
  Or.inr (by decide +kernel)

def cell2229 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 20, 24], ![6, 222, 234, 246, 294], 6544985/10^8, 222199613/10^8⟩
theorem cell2229_ok : cell2229.linearCheck = true ∨ cell2229.check = true :=
  Or.inr (by decide +kernel)

def cell2230 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 20, 25], ![6, 222, 234, 246, 306], 6544985/10^8, 211518236/10^8⟩
theorem cell2230_ok : cell2230.linearCheck = true ∨ cell2230.check = true :=
  Or.inl (by decide +kernel)

def cell2231 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 21, 24], ![6, 222, 234, 258, 294], 6544985/10^8, 216841449/10^8⟩
theorem cell2231_ok : cell2231.linearCheck = true ∨ cell2231.check = true :=
  Or.inr (by decide +kernel)

def cell2232 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 21, 25], ![6, 222, 234, 258, 306], 6544985/10^8, 206600747/10^8⟩
theorem cell2232_ok : cell2232.linearCheck = true ∨ cell2232.check = true :=
  Or.inl (by decide +kernel)

def cell2233 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 22, 23], ![6, 222, 234, 270, 282], 6544985/10^8, 219556276/10^8⟩
theorem cell2233_ok : cell2233.linearCheck = true ∨ cell2233.check = true :=
  Or.inr (by decide +kernel)

def cell2234 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 22, 24], ![6, 222, 234, 270, 294], 6544985/10^8, 210582768/10^8⟩
theorem cell2234_ok : cell2234.linearCheck = true ∨ cell2234.check = true :=
  Or.inl (by decide +kernel)

def cell2235 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 22, 25], ![6, 222, 234, 270, 306], 6544985/10^8, 200810642/10^8⟩
theorem cell2235_ok : cell2235.linearCheck = true ∨ cell2235.check = true :=
  Or.inl (by decide +kernel)

def cell2236 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 23, 23], ![6, 222, 234, 282, 282], 6544985/10^8, 211928487/10^8⟩
theorem cell2236_ok : cell2236.linearCheck = true ∨ cell2236.check = true :=
  Or.inl (by decide +kernel)

def cell2237 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 23, 24], ![6, 222, 234, 282, 294], 6544985/10^8, 203452956/10^8⟩
theorem cell2237_ok : cell2237.linearCheck = true ∨ cell2237.check = true :=
  Or.inl (by decide +kernel)

def cell2238 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 23, 25], ![6, 222, 234, 282, 306], 6544985/10^8, 194173794/10^8⟩
theorem cell2238_ok : cell2238.linearCheck = true ∨ cell2238.check = true :=
  Or.inl (by decide +kernel)

def cell2239 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 42, 44], ![6, 222, 234, 510, 534], 6544985/10^8, 207098492/10^8⟩
theorem cell2239_ok : cell2239.linearCheck = true ∨ cell2239.check = true :=
  Or.inl (by decide +kernel)

def cell2240 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 42, 45], ![6, 222, 234, 510, 546], 6544985/10^8, 213444129/10^8⟩
theorem cell2240_ok : cell2240.linearCheck = true ∨ cell2240.check = true :=
  Or.inr (by decide +kernel)

def cell2241 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 43, 44], ![6, 222, 234, 522, 534], 6544985/10^8, 216142761/10^8⟩
theorem cell2241_ok : cell2241.linearCheck = true ∨ cell2241.check = true :=
  Or.inr (by decide +kernel)

def cell2242 : QuadraticCell :=
  ⟨48, ![0, 18, 19, 43, 45], ![6, 222, 234, 522, 546], 6544985/10^8, 222972755/10^8⟩
theorem cell2242_ok : cell2242.linearCheck = true ∨ cell2242.check = true :=
  Or.inr (by decide +kernel)

def cell2243 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 32, 36], ![6, 222, 366, 390, 438], 6544985/10^8, 193323892/10^8⟩
theorem cell2243_ok : cell2243.linearCheck = true ∨ cell2243.check = true :=
  Or.inl (by decide +kernel)

def cell2244 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 32, 37], ![6, 222, 366, 390, 450], 6544985/10^8, 193476395/10^8⟩
theorem cell2244_ok : cell2244.linearCheck = true ∨ cell2244.check = true :=
  Or.inl (by decide +kernel)

def cell2245 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 32, 38], ![6, 222, 366, 390, 462], 6544985/10^8, 192801334/10^8⟩
theorem cell2245_ok : cell2245.linearCheck = true ∨ cell2245.check = true :=
  Or.inl (by decide +kernel)

def cell2246 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 32, 39], ![6, 222, 366, 390, 474], 6544985/10^8, 191301609/10^8⟩
theorem cell2246_ok : cell2246.linearCheck = true ∨ cell2246.check = true :=
  Or.inl (by decide +kernel)

def cell2247 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 32, 40], ![6, 222, 366, 390, 486], 6544985/10^8, 188983664/10^8⟩
theorem cell2247_ok : cell2247.linearCheck = true ∨ cell2247.check = true :=
  Or.inl (by decide +kernel)

def cell2248 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 32, 41], ![6, 222, 366, 390, 498], 6544985/10^8, 185857464/10^8⟩
theorem cell2248_ok : cell2248.linearCheck = true ∨ cell2248.check = true :=
  Or.inl (by decide +kernel)

def cell2249 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 33, 36], ![6, 222, 366, 402, 438], 6544985/10^8, 199940771/10^8⟩
theorem cell2249_ok : cell2249.linearCheck = true ∨ cell2249.check = true :=
  Or.inl (by decide +kernel)

def cell2250 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 33, 37], ![6, 222, 366, 402, 450], 6544985/10^8, 200827436/10^8⟩
theorem cell2250_ok : cell2250.linearCheck = true ∨ cell2250.check = true :=
  Or.inl (by decide +kernel)

def cell2251 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 33, 38], ![6, 222, 366, 402, 462], 6544985/10^8, 200854145/10^8⟩
theorem cell2251_ok : cell2251.linearCheck = true ∨ cell2251.check = true :=
  Or.inl (by decide +kernel)

def cell2252 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 33, 39], ![6, 222, 366, 402, 474], 6544985/10^8, 200020786/10^8⟩
theorem cell2252_ok : cell2252.linearCheck = true ∨ cell2252.check = true :=
  Or.inl (by decide +kernel)

def cell2253 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 33, 40], ![6, 222, 366, 402, 486], 6544985/10^8, 198330926/10^8⟩
theorem cell2253_ok : cell2253.linearCheck = true ∨ cell2253.check = true :=
  Or.inl (by decide +kernel)

def cell2254 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 33, 41], ![6, 222, 366, 402, 498], 6544985/10^8, 195791803/10^8⟩
theorem cell2254_ok : cell2254.linearCheck = true ∨ cell2254.check = true :=
  Or.inl (by decide +kernel)

def cell2255 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 34, 38], ![6, 222, 366, 414, 462], 6544985/10^8, 208078557/10^8⟩
theorem cell2255_ok : cell2255.linearCheck = true ∨ cell2255.check = true :=
  Or.inl (by decide +kernel)

def cell2256 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 34, 39], ![6, 222, 366, 414, 474], 6544985/10^8, 207928119/10^8⟩
theorem cell2256_ok : cell2256.linearCheck = true ∨ cell2256.check = true :=
  Or.inl (by decide +kernel)

def cell2257 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 35, 38], ![6, 222, 366, 426, 462], 6544985/10^8, 214440433/10^8⟩
theorem cell2257_ok : cell2257.linearCheck = true ∨ cell2257.check = true :=
  Or.inr (by decide +kernel)

def cell2258 : QuadraticCell :=
  ⟨48, ![0, 18, 30, 35, 39], ![6, 222, 366, 426, 474], 6544985/10^8, 214984825/10^8⟩
theorem cell2258_ok : cell2258.linearCheck = true ∨ cell2258.check = true :=
  Or.inr (by decide +kernel)

def cell2259 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 32, 36], ![6, 222, 378, 390, 438], 6544985/10^8, 202586608/10^8⟩
theorem cell2259_ok : cell2259.linearCheck = true ∨ cell2259.check = true :=
  Or.inl (by decide +kernel)

def cell2260 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 32, 37], ![6, 222, 378, 390, 450], 6544985/10^8, 203328055/10^8⟩
theorem cell2260_ok : cell2260.linearCheck = true ∨ cell2260.check = true :=
  Or.inl (by decide +kernel)

def cell2261 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 32, 38], ![6, 222, 378, 390, 462], 6544985/10^8, 203199061/10^8⟩
theorem cell2261_ok : cell2261.linearCheck = true ∨ cell2261.check = true :=
  Or.inl (by decide +kernel)

def cell2262 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 32, 39], ![6, 222, 378, 390, 474], 6544985/10^8, 202200179/10^8⟩
theorem cell2262_ok : cell2262.linearCheck = true ∨ cell2262.check = true :=
  Or.inl (by decide +kernel)

def cell2263 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 32, 40], ![6, 222, 378, 390, 486], 6544985/10^8, 200335690/10^8⟩
theorem cell2263_ok : cell2263.linearCheck = true ∨ cell2263.check = true :=
  Or.inl (by decide +kernel)

def cell2264 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 32, 41], ![6, 222, 378, 390, 498], 6544985/10^8, 197613586/10^8⟩
theorem cell2264_ok : cell2264.linearCheck = true ∨ cell2264.check = true :=
  Or.inl (by decide +kernel)

def cell2265 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 33, 36], ![6, 222, 378, 402, 438], 6544985/10^8, 209699937/10^8⟩
theorem cell2265_ok : cell2265.linearCheck = true ∨ cell2265.check = true :=
  Or.inl (by decide +kernel)

def cell2266 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 33, 37], ![6, 222, 378, 402, 450], 6544985/10^8, 211119366/10^8⟩
theorem cell2266_ok : cell2266.linearCheck = true ∨ cell2266.check = true :=
  Or.inl (by decide +kernel)

def cell2267 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 33, 38], ![6, 222, 378, 402, 462], 6544985/10^8, 211637513/10^8⟩
theorem cell2267_ok : cell2267.linearCheck = true ∨ cell2267.check = true :=
  Or.inl (by decide +kernel)

def cell2268 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 33, 39], ![6, 222, 378, 402, 474], 6544985/10^8, 211252140/10^8⟩
theorem cell2268_ok : cell2268.linearCheck = true ∨ cell2268.check = true :=
  Or.inl (by decide +kernel)

def cell2269 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 33, 40], ![6, 222, 378, 402, 486], 6544985/10^8, 209964913/10^8⟩
theorem cell2269_ok : cell2269.linearCheck = true ∨ cell2269.check = true :=
  Or.inl (by decide +kernel)

def cell2270 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 33, 41], ![6, 222, 378, 402, 498], 6544985/10^8, 207781395/10^8⟩
theorem cell2270_ok : cell2270.linearCheck = true ∨ cell2270.check = true :=
  Or.inl (by decide +kernel)

def cell2271 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 34, 38], ![6, 222, 378, 414, 462], 6544985/10^8, 219227945/10^8⟩
theorem cell2271_ok : cell2271.linearCheck = true ∨ cell2271.check = true :=
  Or.inr (by decide +kernel)

def cell2272 : QuadraticCell :=
  ⟨48, ![0, 18, 31, 34, 39], ![6, 222, 378, 414, 474], 6544985/10^8, 219475309/10^8⟩
theorem cell2272_ok : cell2272.linearCheck = true ∨ cell2272.check = true :=
  Or.inr (by decide +kernel)

def cell2273 : QuadraticCell :=
  ⟨48, ![0, 18, 32, 32, 36], ![6, 222, 390, 390, 438], 6544985/10^8, 211047104/10^8⟩
theorem cell2273_ok : cell2273.linearCheck = true ∨ cell2273.check = true :=
  Or.inl (by decide +kernel)

def cell2274 : QuadraticCell :=
  ⟨48, ![0, 18, 32, 32, 37], ![6, 222, 390, 390, 450], 6544985/10^8, 212398997/10^8⟩
theorem cell2274_ok : cell2274.linearCheck = true ∨ cell2274.check = true :=
  Or.inr (by decide +kernel)

def cell2275 : QuadraticCell :=
  ⟨48, ![0, 18, 32, 32, 38], ![6, 222, 390, 390, 462], 6544985/10^8, 212844710/10^8⟩
theorem cell2275_ok : cell2275.linearCheck = true ∨ cell2275.check = true :=
  Or.inr (by decide +kernel)

def cell2276 : QuadraticCell :=
  ⟨48, ![0, 18, 32, 32, 39], ![6, 222, 390, 390, 474], 6544985/10^8, 212382311/10^8⟩
theorem cell2276_ok : cell2276.linearCheck = true ∨ cell2276.check = true :=
  Or.inr (by decide +kernel)

def cell2277 : QuadraticCell :=
  ⟨48, ![0, 18, 32, 32, 40], ![6, 222, 390, 390, 486], 6544985/10^8, 211013803/10^8⟩
theorem cell2277_ok : cell2277.linearCheck = true ∨ cell2277.check = true :=
  Or.inl (by decide +kernel)

def cell2278 : QuadraticCell :=
  ⟨48, ![0, 18, 32, 32, 41], ![6, 222, 390, 390, 498], 6544985/10^8, 208745113/10^8⟩
theorem cell2278_ok : cell2278.linearCheck = true ∨ cell2278.check = true :=
  Or.inl (by decide +kernel)

def cell2279 : QuadraticCell :=
  ⟨48, ![0, 18, 32, 33, 36], ![6, 222, 390, 402, 438], 6544985/10^8, 218661583/10^8⟩
theorem cell2279_ok : cell2279.linearCheck = true ∨ cell2279.check = true :=
  Or.inr (by decide +kernel)

def cell2280 : QuadraticCell :=
  ⟨48, ![0, 18, 32, 33, 37], ![6, 222, 390, 402, 450], 6544985/10^8, 220639300/10^8⟩
theorem cell2280_ok : cell2280.linearCheck = true ∨ cell2280.check = true :=
  Or.inr (by decide +kernel)

def cell2281 : QuadraticCell :=
  ⟨48, ![0, 18, 32, 33, 38], ![6, 222, 390, 402, 462], 6544985/10^8, 221681589/10^8⟩
theorem cell2281_ok : cell2281.linearCheck = true ∨ cell2281.check = true :=
  Or.inr (by decide +kernel)

def cell2282 : QuadraticCell :=
  ⟨48, ![0, 18, 32, 33, 39], ![6, 222, 390, 402, 474], 6544985/10^8, 221783855/10^8⟩
theorem cell2282_ok : cell2282.linearCheck = true ∨ cell2282.check = true :=
  Or.inr (by decide +kernel)

def cell2283 : QuadraticCell :=
  ⟨48, ![0, 18, 32, 33, 40], ![6, 222, 390, 402, 486], 6544985/10^8, 220945647/10^8⟩
theorem cell2283_ok : cell2283.linearCheck = true ∨ cell2283.check = true :=
  Or.inr (by decide +kernel)

def cell2284 : QuadraticCell :=
  ⟨48, ![0, 18, 32, 33, 41], ![6, 222, 390, 402, 498], 6544985/10^8, 219170661/10^8⟩
theorem cell2284_ok : cell2284.linearCheck = true ∨ cell2284.check = true :=
  Or.inr (by decide +kernel)

def cell2285 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 20, 24], ![6, 234, 234, 246, 294], 6544985/10^8, 220139853/10^8⟩
theorem cell2285_ok : cell2285.linearCheck = true ∨ cell2285.check = true :=
  Or.inr (by decide +kernel)

def cell2286 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 20, 25], ![6, 234, 234, 246, 306], 6544985/10^8, 209930529/10^8⟩
theorem cell2286_ok : cell2286.linearCheck = true ∨ cell2286.check = true :=
  Or.inl (by decide +kernel)

def cell2287 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 21, 24], ![6, 234, 234, 258, 294], 6544985/10^8, 215498599/10^8⟩
theorem cell2287_ok : cell2287.linearCheck = true ∨ cell2287.check = true :=
  Or.inr (by decide +kernel)

def cell2288 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 21, 25], ![6, 234, 234, 258, 306], 6544985/10^8, 205779680/10^8⟩
theorem cell2288_ok : cell2288.linearCheck = true ∨ cell2288.check = true :=
  Or.inl (by decide +kernel)

def cell2289 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 22, 22], ![6, 234, 234, 270, 270], 6544985/10^8, 225845475/10^8⟩
theorem cell2289_ok : cell2289.linearCheck = true ∨ cell2289.check = true :=
  Or.inr (by decide +kernel)

def cell2290 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 22, 23], ![6, 234, 234, 270, 282], 6544985/10^8, 218332446/10^8⟩
theorem cell2290_ok : cell2290.linearCheck = true ∨ cell2290.check = true :=
  Or.inr (by decide +kernel)

def cell2291 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 22, 24], ![6, 234, 234, 270, 294], 6544985/10^8, 209954021/10^8⟩
theorem cell2291_ok : cell2291.linearCheck = true ∨ cell2291.check = true :=
  Or.inl (by decide +kernel)

def cell2292 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 22, 25], ![6, 234, 234, 270, 306], 6544985/10^8, 200754772/10^8⟩
theorem cell2292_ok : cell2292.linearCheck = true ∨ cell2292.check = true :=
  Or.inl (by decide +kernel)

def cell2293 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 23, 23], ![6, 234, 234, 282, 282], 6544985/10^8, 211362582/10^8⟩
theorem cell2293_ok : cell2293.linearCheck = true ∨ cell2293.check = true :=
  Or.inl (by decide +kernel)

def cell2294 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 23, 24], ![6, 234, 234, 282, 294], 6544985/10^8, 203531455/10^8⟩
theorem cell2294_ok : cell2294.linearCheck = true ∨ cell2294.check = true :=
  Or.inl (by decide +kernel)

def cell2295 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 23, 25], ![6, 234, 234, 282, 306], 6544985/10^8, 194877874/10^8⟩
theorem cell2295_ok : cell2295.linearCheck = true ∨ cell2295.check = true :=
  Or.inl (by decide +kernel)

def cell2296 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 42, 44], ![6, 234, 234, 510, 534], 6544985/10^8, 198504617/10^8⟩
theorem cell2296_ok : cell2296.linearCheck = true ∨ cell2296.check = true :=
  Or.inl (by decide +kernel)

def cell2297 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 42, 45], ![6, 234, 234, 510, 546], 6544985/10^8, 204308954/10^8⟩
theorem cell2297_ok : cell2297.linearCheck = true ∨ cell2297.check = true :=
  Or.inl (by decide +kernel)

def cell2298 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 43, 44], ![6, 234, 234, 522, 534], 6544985/10^8, 207098492/10^8⟩
theorem cell2298_ok : cell2298.linearCheck = true ∨ cell2298.check = true :=
  Or.inl (by decide +kernel)

def cell2299 : QuadraticCell :=
  ⟨48, ![0, 19, 19, 43, 45], ![6, 234, 234, 522, 546], 6544985/10^8, 213444129/10^8⟩
theorem cell2299_ok : cell2299.linearCheck = true ∨ cell2299.check = true :=
  Or.inr (by decide +kernel)

def cell2300 : QuadraticCell :=
  ⟨48, ![0, 19, 30, 32, 36], ![6, 234, 366, 390, 438], 6544985/10^8, 202977556/10^8⟩
theorem cell2300_ok : cell2300.linearCheck = true ∨ cell2300.check = true :=
  Or.inl (by decide +kernel)

def cell2301 : QuadraticCell :=
  ⟨48, ![0, 19, 30, 32, 37], ![6, 234, 366, 390, 450], 6544985/10^8, 202526296/10^8⟩
theorem cell2301_ok : cell2301.linearCheck = true ∨ cell2301.check = true :=
  Or.inl (by decide +kernel)

def cell2302 : QuadraticCell :=
  ⟨48, ![0, 19, 30, 32, 38], ![6, 234, 366, 390, 462], 6544985/10^8, 201207976/10^8⟩
theorem cell2302_ok : cell2302.linearCheck = true ∨ cell2302.check = true :=
  Or.inl (by decide +kernel)

def cell2303 : QuadraticCell :=
  ⟨48, ![0, 19, 30, 32, 39], ![6, 234, 366, 390, 474], 6544985/10^8, 199028244/10^8⟩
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
end Profiles48_1920_2304
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_1920_2304.all_physical
