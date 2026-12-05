module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles96_1920_2304

def cell1920 : QuadraticCell :=
  ⟨96, ![1, 20, 33, 35, 52], ![9, 123, 201, 213, 315], 3272493/10^8, 232432032/10^8⟩
theorem cell1920_ok : cell1920.linearCheck = true ∨ cell1920.check = true :=
  Or.inr (by decide +kernel)

def cell1921 : QuadraticCell :=
  ⟨96, ![1, 20, 33, 35, 53], ![9, 123, 201, 213, 321], 3272493/10^8, 226244576/10^8⟩
theorem cell1921_ok : cell1921.linearCheck = true ∨ cell1921.check = true :=
  Or.inl (by decide +kernel)

def cell1922 : QuadraticCell :=
  ⟨96, ![1, 20, 60, 64, 82], ![9, 123, 363, 387, 495], 3272493/10^8, 214927321/10^8⟩
theorem cell1922_ok : cell1922.linearCheck = true ∨ cell1922.check = true :=
  Or.inl (by decide +kernel)

def cell1923 : QuadraticCell :=
  ⟨96, ![1, 20, 60, 64, 83], ![9, 123, 363, 387, 501], 3272493/10^8, 216282318/10^8⟩
theorem cell1923_ok : cell1923.linearCheck = true ∨ cell1923.check = true :=
  Or.inl (by decide +kernel)

def cell1924 : QuadraticCell :=
  ⟨96, ![1, 20, 60, 65, 82], ![9, 123, 363, 393, 495], 3272493/10^8, 221345780/10^8⟩
theorem cell1924_ok : cell1924.linearCheck = true ∨ cell1924.check = true :=
  Or.inl (by decide +kernel)

def cell1925 : QuadraticCell :=
  ⟨96, ![1, 20, 60, 65, 83], ![9, 123, 363, 393, 501], 3272493/10^8, 222735306/10^8⟩
theorem cell1925_ok : cell1925.linearCheck = true ∨ cell1925.check = true :=
  Or.inl (by decide +kernel)

def cell1926 : QuadraticCell :=
  ⟨96, ![1, 20, 61, 64, 82], ![9, 123, 369, 387, 495], 3272493/10^8, 221458618/10^8⟩
theorem cell1926_ok : cell1926.linearCheck = true ∨ cell1926.check = true :=
  Or.inl (by decide +kernel)

def cell1927 : QuadraticCell :=
  ⟨96, ![1, 20, 61, 64, 83], ![9, 123, 369, 387, 501], 3272493/10^8, 222798980/10^8⟩
theorem cell1927_ok : cell1927.linearCheck = true ∨ cell1927.check = true :=
  Or.inl (by decide +kernel)

def cell1928 : QuadraticCell :=
  ⟨96, ![1, 20, 61, 65, 82], ![9, 123, 369, 393, 495], 3272493/10^8, 227874626/10^8⟩
theorem cell1928_ok : cell1928.linearCheck = true ∨ cell1928.check = true :=
  Or.inl (by decide +kernel)

def cell1929 : QuadraticCell :=
  ⟨96, ![1, 20, 61, 65, 83], ![9, 123, 369, 393, 501], 3272493/10^8, 229248960/10^8⟩
theorem cell1929_ok : cell1929.linearCheck = true ∨ cell1929.check = true :=
  Or.inr (by decide +kernel)

def cell1930 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 62, 80], ![9, 123, 375, 375, 483], 3272493/10^8, 211703140/10^8⟩
theorem cell1930_ok : cell1930.linearCheck = true ∨ cell1930.check = true :=
  Or.inl (by decide +kernel)

def cell1931 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 62, 81], ![9, 123, 375, 375, 489], 3272493/10^8, 213462182/10^8⟩
theorem cell1931_ok : cell1931.linearCheck = true ∨ cell1931.check = true :=
  Or.inl (by decide +kernel)

def cell1932 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 62, 82], ![9, 123, 375, 375, 495], 3272493/10^8, 214994629/10^8⟩
theorem cell1932_ok : cell1932.linearCheck = true ∨ cell1932.check = true :=
  Or.inl (by decide +kernel)

def cell1933 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 62, 83], ![9, 123, 375, 375, 501], 3272493/10^8, 216298797/10^8⟩
theorem cell1933_ok : cell1933.linearCheck = true ∨ cell1933.check = true :=
  Or.inl (by decide +kernel)

def cell1934 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 62, 84], ![9, 123, 375, 375, 507], 3272493/10^8, 217373256/10^8⟩
theorem cell1934_ok : cell1934.linearCheck = true ∨ cell1934.check = true :=
  Or.inl (by decide +kernel)

def cell1935 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 62, 85], ![9, 123, 375, 375, 513], 3272493/10^8, 218216825/10^8⟩
theorem cell1935_ok : cell1935.linearCheck = true ∨ cell1935.check = true :=
  Or.inl (by decide +kernel)

def cell1936 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 63, 80], ![9, 123, 375, 381, 483], 3272493/10^8, 218188854/10^8⟩
theorem cell1936_ok : cell1936.linearCheck = true ∨ cell1936.check = true :=
  Or.inl (by decide +kernel)

def cell1937 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 63, 81], ![9, 123, 375, 381, 489], 3272493/10^8, 219970530/10^8⟩
theorem cell1937_ok : cell1937.linearCheck = true ∨ cell1937.check = true :=
  Or.inl (by decide +kernel)

def cell1938 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 63, 82], ![9, 123, 375, 381, 495], 3272493/10^8, 221520090/10^8⟩
theorem cell1938_ok : cell1938.linearCheck = true ∨ cell1938.check = true :=
  Or.inl (by decide +kernel)

def cell1939 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 63, 83], ![9, 123, 375, 381, 501], 3272493/10^8, 222835804/10^8⟩
theorem cell1939_ok : cell1939.linearCheck = true ∨ cell1939.check = true :=
  Or.inl (by decide +kernel)

def cell1940 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 63, 84], ![9, 123, 375, 381, 507], 3272493/10^8, 223916204/10^8⟩
theorem cell1940_ok : cell1940.linearCheck = true ∨ cell1940.check = true :=
  Or.inl (by decide +kernel)

def cell1941 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 63, 85], ![9, 123, 375, 381, 513], 3272493/10^8, 224760084/10^8⟩
theorem cell1941_ok : cell1941.linearCheck = true ∨ cell1941.check = true :=
  Or.inl (by decide +kernel)

def cell1942 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 64, 82], ![9, 123, 375, 387, 495], 3272493/10^8, 228002369/10^8⟩
theorem cell1942_ok : cell1942.linearCheck = true ∨ cell1942.check = true :=
  Or.inl (by decide +kernel)

def cell1943 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 64, 83], ![9, 123, 375, 387, 501], 3272493/10^8, 229340914/10^8⟩
theorem cell1943_ok : cell1943.linearCheck = true ∨ cell1943.check = true :=
  Or.inr (by decide +kernel)

def cell1944 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 64, 84], ![9, 123, 375, 387, 507], 3272493/10^8, 230438911/10^8⟩
theorem cell1944_ok : cell1944.linearCheck = true ∨ cell1944.check = true :=
  Or.inr (by decide +kernel)

def cell1945 : QuadraticCell :=
  ⟨96, ![1, 20, 62, 64, 85], ![9, 123, 375, 387, 513], 3272493/10^8, 231295112/10^8⟩
theorem cell1945_ok : cell1945.linearCheck = true ∨ cell1945.check = true :=
  Or.inr (by decide +kernel)

def cell1946 : QuadraticCell :=
  ⟨96, ![1, 20, 63, 63, 80], ![9, 123, 381, 381, 483], 3272493/10^8, 224677938/10^8⟩
theorem cell1946_ok : cell1946.linearCheck = true ∨ cell1946.check = true :=
  Or.inl (by decide +kernel)

def cell1947 : QuadraticCell :=
  ⟨96, ![1, 20, 63, 63, 81], ![9, 123, 381, 381, 489], 3272493/10^8, 226480922/10^8⟩
theorem cell1947_ok : cell1947.linearCheck = true ∨ cell1947.check = true :=
  Or.inl (by decide +kernel)

def cell1948 : QuadraticCell :=
  ⟨96, ![1, 20, 63, 63, 82], ![9, 123, 381, 381, 495], 3272493/10^8, 228046603/10^8⟩
theorem cell1948_ok : cell1948.linearCheck = true ∨ cell1948.check = true :=
  Or.inl (by decide +kernel)

def cell1949 : QuadraticCell :=
  ⟨96, ![1, 20, 63, 63, 83], ![9, 123, 381, 381, 501], 3272493/10^8, 229373199/10^8⟩
theorem cell1949_ok : cell1949.linearCheck = true ∨ cell1949.check = true :=
  Or.inr (by decide +kernel)

def cell1950 : QuadraticCell :=
  ⟨96, ![1, 20, 63, 63, 84], ![9, 123, 381, 381, 507], 3272493/10^8, 230459201/10^8⟩
theorem cell1950_ok : cell1950.linearCheck = true ∨ cell1950.check = true :=
  Or.inr (by decide +kernel)

def cell1951 : QuadraticCell :=
  ⟨96, ![1, 20, 63, 63, 85], ![9, 123, 381, 381, 513], 3272493/10^8, 231303375/10^8⟩
theorem cell1951_ok : cell1951.linearCheck = true ∨ cell1951.check = true :=
  Or.inr (by decide +kernel)

def cell1952 : QuadraticCell :=
  ⟨96, ![1, 20, 64, 66, 86], ![9, 123, 387, 399, 519], 3272493/10^8, 257977410/10^8⟩
theorem cell1952_ok : cell1952.linearCheck = true ∨ cell1952.check = true :=
  Or.inr (by decide +kernel)

def cell1953 : QuadraticCell :=
  ⟨96, ![1, 20, 64, 66, 87], ![9, 123, 387, 399, 525], 3272493/10^8, 258374860/10^8⟩
theorem cell1953_ok : cell1953.linearCheck = true ∨ cell1953.check = true :=
  Or.inr (by decide +kernel)

def cell1954 : QuadraticCell :=
  ⟨96, ![1, 20, 64, 67, 84], ![9, 123, 387, 405, 507], 3272493/10^8, 262719756/10^8⟩
theorem cell1954_ok : cell1954.linearCheck = true ∨ cell1954.check = true :=
  Or.inl (by decide +kernel)

def cell1955 : QuadraticCell :=
  ⟨96, ![1, 20, 64, 67, 85], ![9, 123, 387, 405, 513], 3272493/10^8, 263680420/10^8⟩
theorem cell1955_ok : cell1955.linearCheck = true ∨ cell1955.check = true :=
  Or.inl (by decide +kernel)

def cell1956 : QuadraticCell :=
  ⟨96, ![1, 20, 64, 67, 86], ![9, 123, 387, 405, 519], 3272493/10^8, 264376043/10^8⟩
theorem cell1956_ok : cell1956.linearCheck = true ∨ cell1956.check = true :=
  Or.inl (by decide +kernel)

def cell1957 : QuadraticCell :=
  ⟨96, ![1, 20, 64, 67, 87], ![9, 123, 387, 405, 525], 3272493/10^8, 264805745/10^8⟩
theorem cell1957_ok : cell1957.linearCheck = true ∨ cell1957.check = true :=
  Or.inl (by decide +kernel)

def cell1958 : QuadraticCell :=
  ⟨96, ![1, 20, 65, 65, 86], ![9, 123, 393, 393, 519], 3272493/10^8, 258027112/10^8⟩
theorem cell1958_ok : cell1958.linearCheck = true ∨ cell1958.check = true :=
  Or.inr (by decide +kernel)

def cell1959 : QuadraticCell :=
  ⟨96, ![1, 20, 65, 65, 87], ![9, 123, 393, 393, 525], 3272493/10^8, 258413787/10^8⟩
theorem cell1959_ok : cell1959.linearCheck = true ∨ cell1959.check = true :=
  Or.inr (by decide +kernel)

def cell1960 : QuadraticCell :=
  ⟨96, ![1, 20, 65, 66, 84], ![9, 123, 393, 399, 507], 3272493/10^8, 262884623/10^8⟩
theorem cell1960_ok : cell1960.linearCheck = true ∨ cell1960.check = true :=
  Or.inl (by decide +kernel)

def cell1961 : QuadraticCell :=
  ⟨96, ![1, 20, 65, 66, 85], ![9, 123, 393, 399, 513], 3272493/10^8, 263824582/10^8⟩
theorem cell1961_ok : cell1961.linearCheck = true ∨ cell1961.check = true :=
  Or.inl (by decide +kernel)

def cell1962 : QuadraticCell :=
  ⟨96, ![1, 20, 65, 66, 86], ![9, 123, 393, 399, 519], 3272493/10^8, 264499372/10^8⟩
theorem cell1962_ok : cell1962.linearCheck = true ∨ cell1962.check = true :=
  Or.inl (by decide +kernel)

def cell1963 : QuadraticCell :=
  ⟨96, ![1, 20, 65, 66, 87], ![9, 123, 393, 399, 525], 3272493/10^8, 264908137/10^8⟩
theorem cell1963_ok : cell1963.linearCheck = true ∨ cell1963.check = true :=
  Or.inl (by decide +kernel)

def cell1964 : QuadraticCell :=
  ⟨96, ![1, 20, 65, 67, 84], ![9, 123, 393, 405, 507], 3272493/10^8, 269212333/10^8⟩
theorem cell1964_ok : cell1964.linearCheck = true ∨ cell1964.check = true :=
  Or.inl (by decide +kernel)

def cell1965 : QuadraticCell :=
  ⟨96, ![1, 20, 65, 67, 85], ![9, 123, 393, 405, 513], 3272493/10^8, 270190932/10^8⟩
theorem cell1965_ok : cell1965.linearCheck = true ∨ cell1965.check = true :=
  Or.inl (by decide +kernel)

def cell1966 : QuadraticCell :=
  ⟨96, ![1, 20, 65, 67, 86], ![9, 123, 393, 405, 519], 3272493/10^8, 270900676/10^8⟩
theorem cell1966_ok : cell1966.linearCheck = true ∨ cell1966.check = true :=
  Or.inl (by decide +kernel)

def cell1967 : QuadraticCell :=
  ⟨96, ![1, 20, 65, 67, 87], ![9, 123, 393, 405, 525], 3272493/10^8, 271340645/10^8⟩
theorem cell1967_ok : cell1967.linearCheck = true ∨ cell1967.check = true :=
  Or.inl (by decide +kernel)

def cell1968 : QuadraticCell :=
  ⟨96, ![1, 20, 66, 66, 82], ![9, 123, 399, 399, 495], 3272493/10^8, 266568391/10^8⟩
theorem cell1968_ok : cell1968.linearCheck = true ∨ cell1968.check = true :=
  Or.inl (by decide +kernel)

def cell1969 : QuadraticCell :=
  ⟨96, ![1, 20, 66, 66, 83], ![9, 123, 399, 399, 501], 3272493/10^8, 268070668/10^8⟩
theorem cell1969_ok : cell1969.linearCheck = true ∨ cell1969.check = true :=
  Or.inl (by decide +kernel)

def cell1970 : QuadraticCell :=
  ⟨96, ![1, 20, 66, 67, 82], ![9, 123, 399, 405, 495], 3272493/10^8, 272819393/10^8⟩
theorem cell1970_ok : cell1970.linearCheck = true ∨ cell1970.check = true :=
  Or.inl (by decide +kernel)

def cell1971 : QuadraticCell :=
  ⟨96, ![1, 20, 66, 67, 83], ![9, 123, 399, 405, 501], 3272493/10^8, 274365484/10^8⟩
theorem cell1971_ok : cell1971.linearCheck = true ∨ cell1971.check = true :=
  Or.inl (by decide +kernel)

def cell1972 : QuadraticCell :=
  ⟨96, ![1, 20, 67, 67, 82], ![9, 123, 405, 405, 495], 3272493/10^8, 279083821/10^8⟩
theorem cell1972_ok : cell1972.linearCheck = true ∨ cell1972.check = true :=
  Or.inl (by decide +kernel)

def cell1973 : QuadraticCell :=
  ⟨96, ![1, 20, 67, 67, 83], ![9, 123, 405, 405, 501], 3272493/10^8, 280671691/10^8⟩
theorem cell1973_ok : cell1973.linearCheck = true ∨ cell1973.check = true :=
  Or.inl (by decide +kernel)

def cell1974 : QuadraticCell :=
  ⟨96, ![1, 21, 28, 32, 50], ![9, 129, 171, 195, 303], 3272493/10^8, 275066320/10^8⟩
theorem cell1974_ok : cell1974.linearCheck = true ∨ cell1974.check = true :=
  Or.inl (by decide +kernel)

def cell1975 : QuadraticCell :=
  ⟨96, ![1, 21, 28, 32, 51], ![9, 129, 171, 195, 309], 3272493/10^8, 268873332/10^8⟩
theorem cell1975_ok : cell1975.linearCheck = true ∨ cell1975.check = true :=
  Or.inl (by decide +kernel)

def cell1976 : QuadraticCell :=
  ⟨96, ![1, 21, 28, 33, 50], ![9, 129, 171, 201, 303], 3272493/10^8, 270807289/10^8⟩
theorem cell1976_ok : cell1976.linearCheck = true ∨ cell1976.check = true :=
  Or.inl (by decide +kernel)

def cell1977 : QuadraticCell :=
  ⟨96, ![1, 21, 28, 33, 51], ![9, 129, 171, 201, 309], 3272493/10^8, 264576549/10^8⟩
theorem cell1977_ok : cell1977.linearCheck = true ∨ cell1977.check = true :=
  Or.inl (by decide +kernel)

def cell1978 : QuadraticCell :=
  ⟨96, ![1, 21, 29, 32, 50], ![9, 129, 177, 195, 303], 3272493/10^8, 272248275/10^8⟩
theorem cell1978_ok : cell1978.linearCheck = true ∨ cell1978.check = true :=
  Or.inl (by decide +kernel)

def cell1979 : QuadraticCell :=
  ⟨96, ![1, 21, 29, 32, 51], ![9, 129, 177, 195, 309], 3272493/10^8, 266010696/10^8⟩
theorem cell1979_ok : cell1979.linearCheck = true ∨ cell1979.check = true :=
  Or.inl (by decide +kernel)

def cell1980 : QuadraticCell :=
  ⟨96, ![1, 21, 29, 33, 50], ![9, 129, 177, 201, 303], 3272493/10^8, 268098779/10^8⟩
theorem cell1980_ok : cell1980.linearCheck = true ∨ cell1980.check = true :=
  Or.inl (by decide +kernel)

def cell1981 : QuadraticCell :=
  ⟨96, ![1, 21, 29, 33, 51], ![9, 129, 177, 201, 309], 3272493/10^8, 261824935/10^8⟩
theorem cell1981_ok : cell1981.linearCheck = true ∨ cell1981.check = true :=
  Or.inl (by decide +kernel)

def cell1982 : QuadraticCell :=
  ⟨96, ![1, 21, 30, 30, 50], ![9, 129, 183, 183, 303], 3272493/10^8, 276522760/10^8⟩
theorem cell1982_ok : cell1982.linearCheck = true ∨ cell1982.check = true :=
  Or.inl (by decide +kernel)

def cell1983 : QuadraticCell :=
  ⟨96, ![1, 21, 30, 30, 51], ![9, 129, 183, 183, 309], 3272493/10^8, 270322801/10^8⟩
theorem cell1983_ok : cell1983.linearCheck = true ∨ cell1983.check = true :=
  Or.inl (by decide +kernel)

def cell1984 : QuadraticCell :=
  ⟨96, ![1, 21, 30, 30, 52], ![9, 129, 183, 183, 315], 3272493/10^8, 264294666/10^8⟩
theorem cell1984_ok : cell1984.linearCheck = true ∨ cell1984.check = true :=
  Or.inl (by decide +kernel)

def cell1985 : QuadraticCell :=
  ⟨96, ![1, 21, 30, 30, 53], ![9, 129, 183, 183, 321], 3272493/10^8, 258477077/10^8⟩
theorem cell1985_ok : cell1985.linearCheck = true ∨ cell1985.check = true :=
  Or.inr (by decide +kernel)

def cell1986 : QuadraticCell :=
  ⟨96, ![1, 21, 30, 31, 50], ![9, 129, 183, 189, 303], 3272493/10^8, 272971472/10^8⟩
theorem cell1986_ok : cell1986.linearCheck = true ∨ cell1986.check = true :=
  Or.inl (by decide +kernel)

def cell1987 : QuadraticCell :=
  ⟨96, ![1, 21, 30, 31, 51], ![9, 129, 183, 189, 309], 3272493/10^8, 266730521/10^8⟩
theorem cell1987_ok : cell1987.linearCheck = true ∨ cell1987.check = true :=
  Or.inl (by decide +kernel)

def cell1988 : QuadraticCell :=
  ⟨96, ![1, 21, 30, 31, 52], ![9, 129, 183, 189, 315], 3272493/10^8, 260651362/10^8⟩
theorem cell1988_ok : cell1988.linearCheck = true ∨ cell1988.check = true :=
  Or.inr (by decide +kernel)

def cell1989 : QuadraticCell :=
  ⟨96, ![1, 21, 30, 32, 50], ![9, 129, 183, 195, 303], 3272493/10^8, 269173225/10^8⟩
theorem cell1989_ok : cell1989.linearCheck = true ∨ cell1989.check = true :=
  Or.inl (by decide +kernel)

def cell1990 : QuadraticCell :=
  ⟨96, ![1, 21, 30, 32, 51], ![9, 129, 183, 195, 309], 3272493/10^8, 262894466/10^8⟩
theorem cell1990_ok : cell1990.linearCheck = true ∨ cell1990.check = true :=
  Or.inl (by decide +kernel)

def cell1991 : QuadraticCell :=
  ⟨96, ![1, 21, 30, 32, 52], ![9, 129, 183, 195, 315], 3272493/10^8, 256767654/10^8⟩
theorem cell1991_ok : cell1991.linearCheck = true ∨ cell1991.check = true :=
  Or.inr (by decide +kernel)

def cell1992 : QuadraticCell :=
  ⟨96, ![1, 21, 30, 33, 50], ![9, 129, 183, 201, 303], 3272493/10^8, 265134031/10^8⟩
theorem cell1992_ok : cell1992.linearCheck = true ∨ cell1992.check = true :=
  Or.inl (by decide +kernel)

def cell1993 : QuadraticCell :=
  ⟨96, ![1, 21, 30, 33, 51], ![9, 129, 183, 201, 309], 3272493/10^8, 258820602/10^8⟩
theorem cell1993_ok : cell1993.linearCheck = true ∨ cell1993.check = true :=
  Or.inr (by decide +kernel)

def cell1994 : QuadraticCell :=
  ⟨96, ![1, 21, 31, 31, 50], ![9, 129, 189, 189, 303], 3272493/10^8, 269532291/10^8⟩
theorem cell1994_ok : cell1994.linearCheck = true ∨ cell1994.check = true :=
  Or.inl (by decide +kernel)

def cell1995 : QuadraticCell :=
  ⟨96, ![1, 21, 31, 31, 51], ![9, 129, 189, 189, 309], 3272493/10^8, 263251910/10^8⟩
theorem cell1995_ok : cell1995.linearCheck = true ∨ cell1995.check = true :=
  Or.inl (by decide +kernel)

def cell1996 : QuadraticCell :=
  ⟨96, ![1, 21, 31, 31, 52], ![9, 129, 189, 189, 315], 3272493/10^8, 257123002/10^8⟩
theorem cell1996_ok : cell1996.linearCheck = true ∨ cell1996.check = true :=
  Or.inr (by decide +kernel)

def cell1997 : QuadraticCell :=
  ⟨96, ![1, 21, 31, 32, 50], ![9, 129, 189, 195, 303], 3272493/10^8, 265845661/10^8⟩
theorem cell1997_ok : cell1997.linearCheck = true ∨ cell1997.check = true :=
  Or.inl (by decide +kernel)

def cell1998 : QuadraticCell :=
  ⟨96, ![1, 21, 31, 32, 51], ![9, 129, 189, 195, 309], 3272493/10^8, 259529106/10^8⟩
theorem cell1998_ok : cell1998.linearCheck = true ∨ cell1998.check = true :=
  Or.inr (by decide +kernel)

def cell1999 : QuadraticCell :=
  ⟨96, ![1, 21, 31, 33, 50], ![9, 129, 189, 201, 303], 3272493/10^8, 261917269/10^8⟩
theorem cell1999_ok : cell1999.linearCheck = true ∨ cell1999.check = true :=
  Or.inl (by decide +kernel)

def cell2000 : QuadraticCell :=
  ⟨96, ![1, 21, 31, 33, 55], ![9, 129, 189, 201, 333], 3272493/10^8, 231871098/10^8⟩
theorem cell2000_ok : cell2000.linearCheck = true ∨ cell2000.check = true :=
  Or.inr (by decide +kernel)

def cell2001 : QuadraticCell :=
  ⟨96, ![1, 21, 32, 32, 50], ![9, 129, 195, 195, 303], 3272493/10^8, 262270507/10^8⟩
theorem cell2001_ok : cell2001.linearCheck = true ∨ cell2001.check = true :=
  Or.inl (by decide +kernel)

def cell2002 : QuadraticCell :=
  ⟨96, ![1, 21, 32, 32, 55], ![9, 129, 195, 195, 333], 3272493/10^8, 232211533/10^8⟩
theorem cell2002_ok : cell2002.linearCheck = true ∨ cell2002.check = true :=
  Or.inr (by decide +kernel)

def cell2003 : QuadraticCell :=
  ⟨96, ![1, 21, 32, 33, 50], ![9, 129, 195, 201, 303], 3272493/10^8, 258453126/10^8⟩
theorem cell2003_ok : cell2003.linearCheck = true ∨ cell2003.check = true :=
  Or.inr (by decide +kernel)

def cell2004 : QuadraticCell :=
  ⟨96, ![1, 21, 32, 33, 54], ![9, 129, 195, 201, 327], 3272493/10^8, 233800036/10^8⟩
theorem cell2004_ok : cell2004.linearCheck = true ∨ cell2004.check = true :=
  Or.inr (by decide +kernel)

def cell2005 : QuadraticCell :=
  ⟨96, ![1, 21, 32, 33, 55], ![9, 129, 195, 201, 333], 3272493/10^8, 228133189/10^8⟩
theorem cell2005_ok : cell2005.linearCheck = true ∨ cell2005.check = true :=
  Or.inl (by decide +kernel)

def cell2006 : QuadraticCell :=
  ⟨96, ![1, 21, 32, 35, 53], ![9, 129, 195, 213, 321], 3272493/10^8, 231150059/10^8⟩
theorem cell2006_ok : cell2006.linearCheck = true ∨ cell2006.check = true :=
  Or.inr (by decide +kernel)

def cell2007 : QuadraticCell :=
  ⟨96, ![1, 21, 33, 33, 54], ![9, 129, 201, 201, 327], 3272493/10^8, 229911890/10^8⟩
theorem cell2007_ok : cell2007.linearCheck = true ∨ cell2007.check = true :=
  Or.inr (by decide +kernel)

def cell2008 : QuadraticCell :=
  ⟨96, ![1, 21, 33, 33, 55], ![9, 129, 201, 201, 333], 3272493/10^8, 224171700/10^8⟩
theorem cell2008_ok : cell2008.linearCheck = true ∨ cell2008.check = true :=
  Or.inl (by decide +kernel)

def cell2009 : QuadraticCell :=
  ⟨96, ![1, 21, 33, 34, 53], ![9, 129, 201, 207, 321], 3272493/10^8, 231827362/10^8⟩
theorem cell2009_ok : cell2009.linearCheck = true ∨ cell2009.check = true :=
  Or.inr (by decide +kernel)

def cell2010 : QuadraticCell :=
  ⟨96, ![1, 21, 33, 35, 53], ![9, 129, 201, 213, 321], 3272493/10^8, 227554459/10^8⟩
theorem cell2010_ok : cell2010.linearCheck = true ∨ cell2010.check = true :=
  Or.inl (by decide +kernel)

def cell2011 : QuadraticCell :=
  ⟨96, ![1, 21, 60, 64, 82], ![9, 129, 363, 387, 495], 3272493/10^8, 209086277/10^8⟩
theorem cell2011_ok : cell2011.linearCheck = true ∨ cell2011.check = true :=
  Or.inl (by decide +kernel)

def cell2012 : QuadraticCell :=
  ⟨96, ![1, 21, 60, 64, 83], ![9, 129, 363, 387, 501], 3272493/10^8, 210354992/10^8⟩
theorem cell2012_ok : cell2012.linearCheck = true ∨ cell2012.check = true :=
  Or.inl (by decide +kernel)

def cell2013 : QuadraticCell :=
  ⟨96, ![1, 21, 60, 65, 82], ![9, 129, 363, 393, 495], 3272493/10^8, 215486769/10^8⟩
theorem cell2013_ok : cell2013.linearCheck = true ∨ cell2013.check = true :=
  Or.inl (by decide +kernel)

def cell2014 : QuadraticCell :=
  ⟨96, ![1, 21, 60, 65, 83], ![9, 129, 363, 393, 501], 3272493/10^8, 216793619/10^8⟩
theorem cell2014_ok : cell2014.linearCheck = true ∨ cell2014.check = true :=
  Or.inl (by decide +kernel)

def cell2015 : QuadraticCell :=
  ⟨96, ![1, 21, 61, 64, 82], ![9, 129, 369, 387, 495], 3272493/10^8, 215622513/10^8⟩
theorem cell2015_ok : cell2015.linearCheck = true ∨ cell2015.check = true :=
  Or.inl (by decide +kernel)

def cell2016 : QuadraticCell :=
  ⟨96, ![1, 21, 61, 64, 83], ![9, 129, 369, 387, 501], 3272493/10^8, 216878764/10^8⟩
theorem cell2016_ok : cell2016.linearCheck = true ∨ cell2016.check = true :=
  Or.inl (by decide +kernel)

def cell2017 : QuadraticCell :=
  ⟨96, ![1, 21, 61, 65, 82], ![9, 129, 369, 393, 495], 3272493/10^8, 222020876/10^8⟩
theorem cell2017_ok : cell2017.linearCheck = true ∨ cell2017.check = true :=
  Or.inl (by decide +kernel)

def cell2018 : QuadraticCell :=
  ⟨96, ![1, 21, 61, 65, 83], ![9, 129, 369, 393, 501], 3272493/10^8, 223314517/10^8⟩
theorem cell2018_ok : cell2018.linearCheck = true ∨ cell2018.check = true :=
  Or.inl (by decide +kernel)

def cell2019 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 62, 80], ![9, 129, 375, 375, 483], 3272493/10^8, 206077186/10^8⟩
theorem cell2019_ok : cell2019.linearCheck = true ∨ cell2019.check = true :=
  Or.inl (by decide +kernel)

def cell2020 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 62, 81], ![9, 129, 375, 375, 489], 3272493/10^8, 207738132/10^8⟩
theorem cell2020_ok : cell2020.linearCheck = true ∨ cell2020.check = true :=
  Or.inl (by decide +kernel)

def cell2021 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 62, 82], ![9, 129, 375, 375, 495], 3272493/10^8, 209177557/10^8⟩
theorem cell2021_ok : cell2021.linearCheck = true ∨ cell2021.check = true :=
  Or.inl (by decide +kernel)

def cell2022 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 62, 83], ![9, 129, 375, 375, 501], 3272493/10^8, 210393901/10^8⟩
theorem cell2022_ok : cell2022.linearCheck = true ∨ cell2022.check = true :=
  Or.inl (by decide +kernel)

def cell2023 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 62, 84], ![9, 129, 375, 375, 507], 3272493/10^8, 211385844/10^8⟩
theorem cell2023_ok : cell2023.linearCheck = true ∨ cell2023.check = true :=
  Or.inl (by decide +kernel)

def cell2024 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 62, 85], ![9, 129, 375, 375, 513], 3272493/10^8, 212152314/10^8⟩
theorem cell2024_ok : cell2024.linearCheck = true ∨ cell2024.check = true :=
  Or.inl (by decide +kernel)

def cell2025 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 63, 80], ![9, 129, 375, 381, 483], 3272493/10^8, 212548440/10^8⟩
theorem cell2025_ok : cell2025.linearCheck = true ∨ cell2025.check = true :=
  Or.inl (by decide +kernel)

def cell2026 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 63, 81], ![9, 129, 375, 381, 489], 3272493/10^8, 214235707/10^8⟩
theorem cell2026_ok : cell2026.linearCheck = true ∨ cell2026.check = true :=
  Or.inl (by decide +kernel)

def cell2027 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 63, 82], ![9, 129, 375, 381, 495], 3272493/10^8, 215695587/10^8⟩
theorem cell2027_ok : cell2027.linearCheck = true ∨ cell2027.check = true :=
  Or.inl (by decide +kernel)

def cell2028 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 63, 83], ![9, 129, 375, 381, 501], 3272493/10^8, 216926474/10^8⟩
theorem cell2028_ok : cell2028.linearCheck = true ∨ cell2028.check = true :=
  Or.inl (by decide +kernel)

def cell2029 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 63, 84], ![9, 129, 375, 381, 507], 3272493/10^8, 217927018/10^8⟩
theorem cell2029_ok : cell2029.linearCheck = true ∨ cell2029.check = true :=
  Or.inl (by decide +kernel)

def cell2030 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 63, 85], ![9, 129, 375, 381, 513], 3272493/10^8, 218696120/10^8⟩
theorem cell2030_ok : cell2030.linearCheck = true ∨ cell2030.check = true :=
  Or.inl (by decide +kernel)

def cell2031 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 64, 82], ![9, 129, 375, 387, 495], 3272493/10^8, 222165295/10^8⟩
theorem cell2031_ok : cell2031.linearCheck = true ∨ cell2031.check = true :=
  Or.inl (by decide +kernel)

def cell2032 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 64, 83], ![9, 129, 375, 387, 501], 3272493/10^8, 223422149/10^8⟩
theorem cell2032_ok : cell2032.linearCheck = true ∨ cell2032.check = true :=
  Or.inl (by decide +kernel)

def cell2033 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 64, 84], ![9, 129, 375, 387, 507], 3272493/10^8, 224443117/10^8⟩
theorem cell2033_ok : cell2033.linearCheck = true ∨ cell2033.check = true :=
  Or.inl (by decide +kernel)

def cell2034 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 64, 85], ![9, 129, 375, 387, 513], 3272493/10^8, 225227060/10^8⟩
theorem cell2034_ok : cell2034.linearCheck = true ∨ cell2034.check = true :=
  Or.inl (by decide +kernel)

def cell2035 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 65, 82], ![9, 129, 375, 393, 495], 3272493/10^8, 228564251/10^8⟩
theorem cell2035_ok : cell2035.linearCheck = true ∨ cell2035.check = true :=
  Or.inl (by decide +kernel)

def cell2036 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 65, 83], ![9, 129, 375, 393, 501], 3272493/10^8, 229857411/10^8⟩
theorem cell2036_ok : cell2036.linearCheck = true ∨ cell2036.check = true :=
  Or.inr (by decide +kernel)

def cell2037 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 65, 84], ![9, 129, 375, 393, 507], 3272493/10^8, 230909537/10^8⟩
theorem cell2037_ok : cell2037.linearCheck = true ∨ cell2037.check = true :=
  Or.inr (by decide +kernel)

def cell2038 : QuadraticCell :=
  ⟨96, ![1, 21, 62, 65, 85], ![9, 129, 375, 393, 513], 3272493/10^8, 231719434/10^8⟩
theorem cell2038_ok : cell2038.linearCheck = true ∨ cell2038.check = true :=
  Or.inr (by decide +kernel)

def cell2039 : QuadraticCell :=
  ⟨96, ![1, 21, 63, 63, 80], ![9, 129, 381, 381, 483], 3272493/10^8, 219024005/10^8⟩
theorem cell2039_ok : cell2039.linearCheck = true ∨ cell2039.check = true :=
  Or.inl (by decide +kernel)

def cell2040 : QuadraticCell :=
  ⟨96, ![1, 21, 63, 63, 81], ![9, 129, 381, 381, 489], 3272493/10^8, 220736015/10^8⟩
theorem cell2040_ok : cell2040.linearCheck = true ∨ cell2040.check = true :=
  Or.inl (by decide +kernel)

def cell2041 : QuadraticCell :=
  ⟨96, ![1, 21, 63, 63, 82], ![9, 129, 381, 381, 495], 3272493/10^8, 222215132/10^8⟩
theorem cell2041_ok : cell2041.linearCheck = true ∨ cell2041.check = true :=
  Or.inl (by decide +kernel)

def cell2042 : QuadraticCell :=
  ⟨96, ![1, 21, 63, 63, 83], ![9, 129, 381, 381, 501], 3272493/10^8, 223459706/10^8⟩
theorem cell2042_ok : cell2042.linearCheck = true ∨ cell2042.check = true :=
  Or.inl (by decide +kernel)

def cell2043 : QuadraticCell :=
  ⟨96, ![1, 21, 63, 63, 84], ![9, 129, 381, 381, 507], 3272493/10^8, 224468346/10^8⟩
theorem cell2043_ok : cell2043.linearCheck = true ∨ cell2043.check = true :=
  Or.inl (by decide +kernel)

def cell2044 : QuadraticCell :=
  ⟨96, ![1, 21, 63, 63, 85], ![9, 129, 381, 381, 513], 3272493/10^8, 225239927/10^8⟩
theorem cell2044_ok : cell2044.linearCheck = true ∨ cell2044.check = true :=
  Or.inl (by decide +kernel)

def cell2045 : QuadraticCell :=
  ⟨96, ![1, 21, 63, 64, 82], ![9, 129, 381, 387, 495], 3272493/10^8, 228687247/10^8⟩
theorem cell2045_ok : cell2045.linearCheck = true ∨ cell2045.check = true :=
  Or.inr (by decide +kernel)

def cell2046 : QuadraticCell :=
  ⟨96, ![1, 21, 63, 64, 83], ![9, 129, 381, 387, 501], 3272493/10^8, 229956651/10^8⟩
theorem cell2046_ok : cell2046.linearCheck = true ∨ cell2046.check = true :=
  Or.inr (by decide +kernel)

def cell2047 : QuadraticCell :=
  ⟨96, ![1, 21, 63, 64, 84], ![9, 129, 381, 387, 507], 3272493/10^8, 230984903/10^8⟩
theorem cell2047_ok : cell2047.linearCheck = true ∨ cell2047.check = true :=
  Or.inr (by decide +kernel)

def cell2048 : QuadraticCell :=
  ⟨96, ![1, 21, 63, 64, 85], ![9, 129, 381, 387, 513], 3272493/10^8, 231770835/10^8⟩
theorem cell2048_ok : cell2048.linearCheck = true ∨ cell2048.check = true :=
  Or.inr (by decide +kernel)

def cell2049 : QuadraticCell :=
  ⟨96, ![1, 21, 64, 67, 86], ![9, 129, 387, 405, 519], 3272493/10^8, 258214559/10^8⟩
theorem cell2049_ok : cell2049.linearCheck = true ∨ cell2049.check = true :=
  Or.inr (by decide +kernel)

def cell2050 : QuadraticCell :=
  ⟨96, ![1, 21, 64, 67, 87], ![9, 129, 387, 405, 525], 3272493/10^8, 258591134/10^8⟩
theorem cell2050_ok : cell2050.linearCheck = true ∨ cell2050.check = true :=
  Or.inr (by decide +kernel)

def cell2051 : QuadraticCell :=
  ⟨96, ![1, 21, 65, 66, 86], ![9, 129, 393, 399, 519], 3272493/10^8, 258345059/10^8⟩
theorem cell2051_ok : cell2051.linearCheck = true ∨ cell2051.check = true :=
  Or.inr (by decide +kernel)

def cell2052 : QuadraticCell :=
  ⟨96, ![1, 21, 65, 66, 87], ![9, 129, 393, 399, 525], 3272493/10^8, 258700209/10^8⟩
theorem cell2052_ok : cell2052.linearCheck = true ∨ cell2052.check = true :=
  Or.inr (by decide +kernel)

def cell2053 : QuadraticCell :=
  ⟨96, ![1, 21, 65, 67, 84], ![9, 129, 393, 405, 507], 3272493/10^8, 263160259/10^8⟩
theorem cell2053_ok : cell2053.linearCheck = true ∨ cell2053.check = true :=
  Or.inl (by decide +kernel)

def cell2054 : QuadraticCell :=
  ⟨96, ![1, 21, 65, 67, 85], ![9, 129, 393, 405, 513], 3272493/10^8, 264080215/10^8⟩
theorem cell2054_ok : cell2054.linearCheck = true ∨ cell2054.check = true :=
  Or.inl (by decide +kernel)

def cell2055 : QuadraticCell :=
  ⟨96, ![1, 21, 65, 67, 86], ![9, 129, 393, 405, 519], 3272493/10^8, 264734806/10^8⟩
theorem cell2055_ok : cell2055.linearCheck = true ∨ cell2055.check = true :=
  Or.inl (by decide +kernel)

def cell2056 : QuadraticCell :=
  ⟨96, ![1, 21, 65, 67, 87], ![9, 129, 393, 405, 525], 3272493/10^8, 265123202/10^8⟩
theorem cell2056_ok : cell2056.linearCheck = true ∨ cell2056.check = true :=
  Or.inl (by decide +kernel)

def cell2057 : QuadraticCell :=
  ⟨96, ![1, 21, 66, 66, 82], ![9, 129, 399, 399, 495], 3272493/10^8, 260647997/10^8⟩
theorem cell2057_ok : cell2057.linearCheck = true ∨ cell2057.check = true :=
  Or.inr (by decide +kernel)

def cell2058 : QuadraticCell :=
  ⟨96, ![1, 21, 66, 66, 83], ![9, 129, 399, 399, 501], 3272493/10^8, 262084753/10^8⟩
theorem cell2058_ok : cell2058.linearCheck = true ∨ cell2058.check = true :=
  Or.inl (by decide +kernel)

def cell2059 : QuadraticCell :=
  ⟨96, ![1, 21, 66, 67, 82], ![9, 129, 399, 405, 495], 3272493/10^8, 266878591/10^8⟩
theorem cell2059_ok : cell2059.linearCheck = true ∨ cell2059.check = true :=
  Or.inl (by decide +kernel)

def cell2060 : QuadraticCell :=
  ⟨96, ![1, 21, 66, 67, 83], ![9, 129, 399, 405, 501], 3272493/10^8, 268361777/10^8⟩
theorem cell2060_ok : cell2060.linearCheck = true ∨ cell2060.check = true :=
  Or.inl (by decide +kernel)

def cell2061 : QuadraticCell :=
  ⟨96, ![1, 21, 67, 67, 82], ![9, 129, 405, 405, 495], 3272493/10^8, 273123835/10^8⟩
theorem cell2061_ok : cell2061.linearCheck = true ∨ cell2061.check = true :=
  Or.inl (by decide +kernel)

def cell2062 : QuadraticCell :=
  ⟨96, ![1, 21, 67, 67, 83], ![9, 129, 405, 405, 501], 3272493/10^8, 274651256/10^8⟩
theorem cell2062_ok : cell2062.linearCheck = true ∨ cell2062.check = true :=
  Or.inl (by decide +kernel)

def cell2063 : QuadraticCell :=
  ⟨96, ![1, 22, 30, 32, 50], ![9, 135, 183, 195, 303], 3272493/10^8, 269547545/10^8⟩
theorem cell2063_ok : cell2063.linearCheck = true ∨ cell2063.check = true :=
  Or.inl (by decide +kernel)

def cell2064 : QuadraticCell :=
  ⟨96, ![1, 22, 30, 32, 51], ![9, 135, 183, 195, 309], 3272493/10^8, 263225426/10^8⟩
theorem cell2064_ok : cell2064.linearCheck = true ∨ cell2064.check = true :=
  Or.inl (by decide +kernel)

def cell2065 : QuadraticCell :=
  ⟨96, ![1, 22, 30, 33, 50], ![9, 135, 183, 201, 303], 3272493/10^8, 265635274/10^8⟩
theorem cell2065_ok : cell2065.linearCheck = true ∨ cell2065.check = true :=
  Or.inl (by decide +kernel)

def cell2066 : QuadraticCell :=
  ⟨96, ![1, 22, 30, 33, 51], ![9, 135, 183, 201, 309], 3272493/10^8, 259280965/10^8⟩
theorem cell2066_ok : cell2066.linearCheck = true ∨ cell2066.check = true :=
  Or.inr (by decide +kernel)

def cell2067 : QuadraticCell :=
  ⟨96, ![1, 22, 31, 32, 50], ![9, 135, 189, 195, 303], 3272493/10^8, 266358366/10^8⟩
theorem cell2067_ok : cell2067.linearCheck = true ∨ cell2067.check = true :=
  Or.inl (by decide +kernel)

def cell2068 : QuadraticCell :=
  ⟨96, ![1, 22, 31, 32, 51], ![9, 135, 189, 195, 309], 3272493/10^8, 260001330/10^8⟩
theorem cell2068_ok : cell2068.linearCheck = true ∨ cell2068.check = true :=
  Or.inr (by decide +kernel)

def cell2069 : QuadraticCell :=
  ⟨96, ![1, 22, 31, 33, 50], ![9, 135, 189, 201, 303], 3272493/10^8, 262560297/10^8⟩
theorem cell2069_ok : cell2069.linearCheck = true ∨ cell2069.check = true :=
  Or.inl (by decide +kernel)

def cell2070 : QuadraticCell :=
  ⟨96, ![1, 22, 32, 32, 50], ![9, 135, 195, 195, 303], 3272493/10^8, 262919432/10^8⟩
theorem cell2070_ok : cell2070.linearCheck = true ∨ cell2070.check = true :=
  Or.inl (by decide +kernel)

def cell2071 : QuadraticCell :=
  ⟨96, ![1, 22, 32, 32, 51], ![9, 135, 195, 195, 309], 3272493/10^8, 256530834/10^8⟩
theorem cell2071_ok : cell2071.linearCheck = true ∨ cell2071.check = true :=
  Or.inr (by decide +kernel)

def cell2072 : QuadraticCell :=
  ⟨96, ![1, 22, 32, 33, 50], ![9, 135, 195, 201, 303], 3272493/10^8, 259235833/10^8⟩
theorem cell2072_ok : cell2072.linearCheck = true ∨ cell2072.check = true :=
  Or.inr (by decide +kernel)

def cell2073 : QuadraticCell :=
  ⟨96, ![1, 22, 32, 35, 53], ![9, 135, 195, 213, 321], 3272493/10^8, 232065494/10^8⟩
theorem cell2073_ok : cell2073.linearCheck = true ∨ cell2073.check = true :=
  Or.inr (by decide +kernel)

def cell2074 : QuadraticCell :=
  ⟨96, ![1, 22, 33, 34, 53], ![9, 135, 201, 207, 321], 3272493/10^8, 232757150/10^8⟩
theorem cell2074_ok : cell2074.linearCheck = true ∨ cell2074.check = true :=
  Or.inr (by decide +kernel)

def cell2075 : QuadraticCell :=
  ⟨96, ![1, 22, 33, 35, 53], ![9, 135, 201, 213, 321], 3272493/10^8, 228625164/10^8⟩
theorem cell2075_ok : cell2075.linearCheck = true ∨ cell2075.check = true :=
  Or.inr (by decide +kernel)

def cell2076 : QuadraticCell :=
  ⟨96, ![1, 22, 62, 64, 82], ![9, 135, 375, 387, 495], 3272493/10^8, 216582586/10^8⟩
theorem cell2076_ok : cell2076.linearCheck = true ∨ cell2076.check = true :=
  Or.inl (by decide +kernel)

def cell2077 : QuadraticCell :=
  ⟨96, ![1, 22, 62, 64, 83], ![9, 135, 375, 387, 501], 3272493/10^8, 217742018/10^8⟩
theorem cell2077_ok : cell2077.linearCheck = true ∨ cell2077.check = true :=
  Or.inl (by decide +kernel)

def cell2078 : QuadraticCell :=
  ⟨96, ![1, 22, 62, 64, 84], ![9, 135, 375, 387, 507], 3272493/10^8, 218670314/10^8⟩
theorem cell2078_ok : cell2078.linearCheck = true ∨ cell2078.check = true :=
  Or.inl (by decide +kernel)

def cell2079 : QuadraticCell :=
  ⟨96, ![1, 22, 62, 64, 85], ![9, 135, 375, 387, 513], 3272493/10^8, 219366454/10^8⟩
theorem cell2079_ok : cell2079.linearCheck = true ∨ cell2079.check = true :=
  Or.inl (by decide +kernel)

def cell2080 : QuadraticCell :=
  ⟨96, ![1, 22, 62, 65, 82], ![9, 135, 375, 393, 495], 3272493/10^8, 222959900/10^8⟩
theorem cell2080_ok : cell2080.linearCheck = true ∨ cell2080.check = true :=
  Or.inl (by decide +kernel)

def cell2081 : QuadraticCell :=
  ⟨96, ![1, 22, 62, 65, 83], ![9, 135, 375, 393, 501], 3272493/10^8, 224159454/10^8⟩
theorem cell2081_ok : cell2081.linearCheck = true ∨ cell2081.check = true :=
  Or.inl (by decide +kernel)

def cell2082 : QuadraticCell :=
  ⟨96, ![1, 22, 62, 65, 84], ![9, 135, 375, 393, 507], 3272493/10^8, 225122433/10^8⟩
theorem cell2082_ok : cell2082.linearCheck = true ∨ cell2082.check = true :=
  Or.inl (by decide +kernel)

def cell2083 : QuadraticCell :=
  ⟨96, ![1, 22, 62, 65, 85], ![9, 135, 375, 393, 513], 3272493/10^8, 225847761/10^8⟩
theorem cell2083_ok : cell2083.linearCheck = true ∨ cell2083.check = true :=
  Or.inl (by decide +kernel)

def cell2084 : QuadraticCell :=
  ⟨96, ![1, 22, 63, 64, 82], ![9, 135, 381, 387, 495], 3272493/10^8, 223095594/10^8⟩
theorem cell2084_ok : cell2084.linearCheck = true ∨ cell2084.check = true :=
  Or.inl (by decide +kernel)

def cell2085 : QuadraticCell :=
  ⟨96, ![1, 22, 63, 64, 83], ![9, 135, 381, 387, 501], 3272493/10^8, 224270774/10^8⟩
theorem cell2085_ok : cell2085.linearCheck = true ∨ cell2085.check = true :=
  Or.inl (by decide +kernel)

def cell2086 : QuadraticCell :=
  ⟨96, ![1, 22, 63, 64, 84], ![9, 135, 381, 387, 507], 3272493/10^8, 225209254/10^8⟩
theorem cell2086_ok : cell2086.linearCheck = true ∨ cell2086.check = true :=
  Or.inl (by decide +kernel)

def cell2087 : QuadraticCell :=
  ⟨96, ![1, 22, 63, 64, 85], ![9, 135, 381, 387, 513], 3272493/10^8, 225909986/10^8⟩
theorem cell2087_ok : cell2087.linearCheck = true ∨ cell2087.check = true :=
  Or.inl (by decide +kernel)

def cell2088 : QuadraticCell :=
  ⟨96, ![1, 22, 63, 65, 82], ![9, 135, 381, 393, 495], 3272493/10^8, 229476916/10^8⟩
theorem cell2088_ok : cell2088.linearCheck = true ∨ cell2088.check = true :=
  Or.inr (by decide +kernel)

def cell2089 : QuadraticCell :=
  ⟨96, ![1, 22, 63, 65, 83], ![9, 135, 381, 393, 501], 3272493/10^8, 230690627/10^8⟩
theorem cell2089_ok : cell2089.linearCheck = true ∨ cell2089.check = true :=
  Or.inr (by decide +kernel)

def cell2090 : QuadraticCell :=
  ⟨96, ![1, 22, 63, 65, 84], ![9, 135, 381, 393, 507], 3272493/10^8, 231662518/10^8⟩
theorem cell2090_ok : cell2090.linearCheck = true ∨ cell2090.check = true :=
  Or.inr (by decide +kernel)

def cell2091 : QuadraticCell :=
  ⟨96, ![1, 22, 63, 65, 85], ![9, 135, 381, 393, 513], 3272493/10^8, 232391484/10^8⟩
theorem cell2091_ok : cell2091.linearCheck = true ∨ cell2091.check = true :=
  Or.inr (by decide +kernel)

def cell2092 : QuadraticCell :=
  ⟨96, ![1, 22, 64, 64, 82], ![9, 135, 387, 387, 495], 3272493/10^8, 229557085/10^8⟩
theorem cell2092_ok : cell2092.linearCheck = true ∨ cell2092.check = true :=
  Or.inr (by decide +kernel)

def cell2093 : QuadraticCell :=
  ⟨96, ![1, 22, 64, 64, 83], ![9, 135, 387, 387, 501], 3272493/10^8, 230759009/10^8⟩
theorem cell2093_ok : cell2093.linearCheck = true ∨ cell2093.check = true :=
  Or.inr (by decide +kernel)

def cell2094 : QuadraticCell :=
  ⟨96, ![1, 22, 64, 64, 84], ![9, 135, 387, 387, 507], 3272493/10^8, 231719042/10^8⟩
theorem cell2094_ok : cell2094.linearCheck = true ∨ cell2094.check = true :=
  Or.inr (by decide +kernel)

def cell2095 : QuadraticCell :=
  ⟨96, ![1, 22, 64, 64, 85], ![9, 135, 387, 387, 513], 3272493/10^8, 232436090/10^8⟩
theorem cell2095_ok : cell2095.linearCheck = true ∨ cell2095.check = true :=
  Or.inr (by decide +kernel)

def cell2096 : QuadraticCell :=
  ⟨96, ![1, 23, 30, 32, 50], ![9, 141, 183, 195, 303], 3272493/10^8, 269652521/10^8⟩
theorem cell2096_ok : cell2096.linearCheck = true ∨ cell2096.check = true :=
  Or.inl (by decide +kernel)

def cell2097 : QuadraticCell :=
  ⟨96, ![1, 23, 30, 32, 51], ![9, 141, 183, 195, 309], 3272493/10^8, 263290831/10^8⟩
theorem cell2097_ok : cell2097.linearCheck = true ∨ cell2097.check = true :=
  Or.inl (by decide +kernel)

def cell2098 : QuadraticCell :=
  ⟨96, ![1, 23, 30, 33, 50], ![9, 141, 183, 201, 303], 3272493/10^8, 265869605/10^8⟩
theorem cell2098_ok : cell2098.linearCheck = true ∨ cell2098.check = true :=
  Or.inl (by decide +kernel)

def cell2099 : QuadraticCell :=
  ⟨96, ![1, 23, 30, 33, 51], ![9, 141, 183, 201, 309], 3272493/10^8, 259478324/10^8⟩
theorem cell2099_ok : cell2099.linearCheck = true ∨ cell2099.check = true :=
  Or.inr (by decide +kernel)

def cell2100 : QuadraticCell :=
  ⟨96, ![1, 23, 31, 32, 50], ![9, 141, 189, 195, 303], 3272493/10^8, 266603735/10^8⟩
theorem cell2100_ok : cell2100.linearCheck = true ∨ cell2100.check = true :=
  Or.inl (by decide +kernel)

def cell2101 : QuadraticCell :=
  ⟨96, ![1, 23, 31, 32, 51], ![9, 141, 189, 195, 309], 3272493/10^8, 260210102/10^8⟩
theorem cell2101_ok : cell2101.linearCheck = true ∨ cell2101.check = true :=
  Or.inr (by decide +kernel)

def cell2102 : QuadraticCell :=
  ⟨96, ![1, 23, 31, 33, 50], ![9, 141, 189, 201, 303], 3272493/10^8, 262938446/10^8⟩
theorem cell2102_ok : cell2102.linearCheck = true ∨ cell2102.check = true :=
  Or.inl (by decide +kernel)

def cell2103 : QuadraticCell :=
  ⟨96, ![1, 23, 31, 33, 51], ![9, 141, 189, 201, 309], 3272493/10^8, 256517342/10^8⟩
theorem cell2103_ok : cell2103.linearCheck = true ∨ cell2103.check = true :=
  Or.inr (by decide +kernel)

def cell2104 : QuadraticCell :=
  ⟨96, ![1, 23, 32, 32, 50], ![9, 141, 195, 195, 303], 3272493/10^8, 263303264/10^8⟩
theorem cell2104_ok : cell2104.linearCheck = true ∨ cell2104.check = true :=
  Or.inl (by decide +kernel)

def cell2105 : QuadraticCell :=
  ⟨96, ![1, 23, 32, 32, 51], ![9, 141, 195, 195, 309], 3272493/10^8, 256881070/10^8⟩
theorem cell2105_ok : cell2105.linearCheck = true ∨ cell2105.check = true :=
  Or.inr (by decide +kernel)

def cell2106 : QuadraticCell :=
  ⟨96, ![1, 23, 32, 33, 50], ![9, 141, 195, 201, 303], 3272493/10^8, 259755931/10^8⟩
theorem cell2106_ok : cell2106.linearCheck = true ∨ cell2106.check = true :=
  Or.inr (by decide +kernel)

def cell2107 : QuadraticCell :=
  ⟨96, ![1, 23, 32, 35, 53], ![9, 141, 195, 213, 321], 3272493/10^8, 232737619/10^8⟩
theorem cell2107_ok : cell2107.linearCheck = true ∨ cell2107.check = true :=
  Or.inr (by decide +kernel)

def cell2108 : QuadraticCell :=
  ⟨96, ![1, 23, 33, 33, 50], ![9, 141, 201, 201, 303], 3272493/10^8, 256326592/10^8⟩
theorem cell2108_ok : cell2108.linearCheck = true ∨ cell2108.check = true :=
  Or.inr (by decide +kernel)

def cell2109 : QuadraticCell :=
  ⟨96, ![1, 23, 33, 34, 53], ![9, 141, 201, 207, 321], 3272493/10^8, 233443106/10^8⟩
theorem cell2109_ok : cell2109.linearCheck = true ∨ cell2109.check = true :=
  Or.inr (by decide +kernel)

def cell2110 : QuadraticCell :=
  ⟨96, ![1, 23, 33, 35, 53], ![9, 141, 201, 213, 321], 3272493/10^8, 229455479/10^8⟩
theorem cell2110_ok : cell2110.linearCheck = true ∨ cell2110.check = true :=
  Or.inr (by decide +kernel)

def cell2111 : QuadraticCell :=
  ⟨96, ![1, 23, 62, 64, 82], ![9, 141, 375, 387, 495], 3272493/10^8, 211299228/10^8⟩
theorem cell2111_ok : cell2111.linearCheck = true ∨ cell2111.check = true :=
  Or.inl (by decide +kernel)

def cell2112 : QuadraticCell :=
  ⟨96, ![1, 23, 62, 64, 83], ![9, 141, 375, 387, 501], 3272493/10^8, 212344943/10^8⟩
theorem cell2112_ok : cell2112.linearCheck = true ∨ cell2112.check = true :=
  Or.inl (by decide +kernel)

def cell2113 : QuadraticCell :=
  ⟨96, ![1, 23, 62, 64, 84], ![9, 141, 375, 387, 507], 3272493/10^8, 213164318/10^8⟩
theorem cell2113_ok : cell2113.linearCheck = true ∨ cell2113.check = true :=
  Or.inl (by decide +kernel)

def cell2114 : QuadraticCell :=
  ⟨96, ![1, 23, 62, 64, 85], ![9, 141, 375, 387, 513], 3272493/10^8, 213756462/10^8⟩
theorem cell2114_ok : cell2114.linearCheck = true ∨ cell2114.check = true :=
  Or.inl (by decide +kernel)

def cell2115 : QuadraticCell :=
  ⟨96, ![1, 23, 62, 65, 82], ![9, 141, 375, 393, 495], 3272493/10^8, 217649582/10^8⟩
theorem cell2115_ok : cell2115.linearCheck = true ∨ cell2115.check = true :=
  Or.inl (by decide +kernel)

def cell2116 : QuadraticCell :=
  ⟨96, ![1, 23, 62, 65, 83], ![9, 141, 375, 393, 501], 3272493/10^8, 218739858/10^8⟩
theorem cell2116_ok : cell2116.linearCheck = true ∨ cell2116.check = true :=
  Or.inl (by decide +kernel)

def cell2117 : QuadraticCell :=
  ⟨96, ![1, 23, 62, 65, 84], ![9, 141, 375, 393, 507], 3272493/10^8, 219598056/10^8⟩
theorem cell2117_ok : cell2117.linearCheck = true ∨ cell2117.check = true :=
  Or.inl (by decide +kernel)

def cell2118 : QuadraticCell :=
  ⟨96, ![1, 23, 62, 65, 85], ![9, 141, 375, 393, 513], 3272493/10^8, 220223230/10^8⟩
theorem cell2118_ok : cell2118.linearCheck = true ∨ cell2118.check = true :=
  Or.inl (by decide +kernel)

def cell2119 : QuadraticCell :=
  ⟨96, ![1, 23, 63, 64, 82], ![9, 141, 381, 387, 495], 3272493/10^8, 217799960/10^8⟩
theorem cell2119_ok : cell2119.linearCheck = true ∨ cell2119.check = true :=
  Or.inl (by decide +kernel)

def cell2120 : QuadraticCell :=
  ⟨96, ![1, 23, 63, 64, 83], ![9, 141, 381, 387, 501], 3272493/10^8, 218865254/10^8⟩
theorem cell2120_ok : cell2120.linearCheck = true ∨ cell2120.check = true :=
  Or.inl (by decide +kernel)

def cell2121 : QuadraticCell :=
  ⟨96, ![1, 23, 63, 64, 84], ![9, 141, 381, 387, 507], 3272493/10^8, 219698337/10^8⟩
theorem cell2121_ok : cell2121.linearCheck = true ∨ cell2121.check = true :=
  Or.inl (by decide +kernel)

def cell2122 : QuadraticCell :=
  ⟨96, ![1, 23, 63, 64, 85], ![9, 141, 381, 387, 513], 3272493/10^8, 220298290/10^8⟩
theorem cell2122_ok : cell2122.linearCheck = true ∨ cell2122.check = true :=
  Or.inl (by decide +kernel)

def cell2123 : QuadraticCell :=
  ⟨96, ![1, 23, 63, 65, 82], ![9, 141, 381, 393, 495], 3272493/10^8, 224155547/10^8⟩
theorem cell2123_ok : cell2123.linearCheck = true ∨ cell2123.check = true :=
  Or.inl (by decide +kernel)

def cell2124 : QuadraticCell :=
  ⟨96, ![1, 23, 63, 65, 83], ![9, 141, 381, 393, 501], 3272493/10^8, 225263536/10^8⟩
theorem cell2124_ok : cell2124.linearCheck = true ∨ cell2124.check = true :=
  Or.inl (by decide +kernel)

def cell2125 : QuadraticCell :=
  ⟨96, ![1, 23, 63, 65, 84], ![9, 141, 381, 393, 507], 3272493/10^8, 226133919/10^8⟩
theorem cell2125_ok : cell2125.linearCheck = true ∨ cell2125.check = true :=
  Or.inl (by decide +kernel)

def cell2126 : QuadraticCell :=
  ⟨96, ![1, 23, 63, 65, 85], ![9, 141, 381, 393, 513], 3272493/10^8, 226765723/10^8⟩
theorem cell2126_ok : cell2126.linearCheck = true ∨ cell2126.check = true :=
  Or.inl (by decide +kernel)

def cell2127 : QuadraticCell :=
  ⟨96, ![1, 23, 64, 64, 82], ![9, 141, 387, 387, 495], 3272493/10^8, 224242776/10^8⟩
theorem cell2127_ok : cell2127.linearCheck = true ∨ cell2127.check = true :=
  Or.inl (by decide +kernel)

def cell2128 : QuadraticCell :=
  ⟨96, ![1, 23, 64, 64, 83], ![9, 141, 387, 387, 501], 3272493/10^8, 225338698/10^8⟩
theorem cell2128_ok : cell2128.linearCheck = true ∨ cell2128.check = true :=
  Or.inl (by decide +kernel)

def cell2129 : QuadraticCell :=
  ⟨96, ![1, 23, 64, 64, 84], ![9, 141, 387, 387, 507], 3272493/10^8, 226196937/10^8⟩
theorem cell2129_ok : cell2129.linearCheck = true ∨ cell2129.check = true :=
  Or.inl (by decide +kernel)

def cell2130 : QuadraticCell :=
  ⟨96, ![1, 23, 64, 64, 85], ![9, 141, 387, 387, 513], 3272493/10^8, 226816534/10^8⟩
theorem cell2130_ok : cell2130.linearCheck = true ∨ cell2130.check = true :=
  Or.inl (by decide +kernel)

def cell2131 : QuadraticCell :=
  ⟨96, ![1, 23, 64, 65, 82], ![9, 141, 387, 393, 495], 3272493/10^8, 230606091/10^8⟩
theorem cell2131_ok : cell2131.linearCheck = true ∨ cell2131.check = true :=
  Or.inr (by decide +kernel)

def cell2132 : QuadraticCell :=
  ⟨96, ![1, 23, 64, 65, 83], ![9, 141, 387, 393, 501], 3272493/10^8, 231742637/10^8⟩
theorem cell2132_ok : cell2132.linearCheck = true ∨ cell2132.check = true :=
  Or.inr (by decide +kernel)

def cell2133 : QuadraticCell :=
  ⟨96, ![1, 23, 64, 65, 84], ![9, 141, 387, 393, 507], 3272493/10^8, 232636421/10^8⟩
theorem cell2133_ok : cell2133.linearCheck = true ∨ cell2133.check = true :=
  Or.inr (by decide +kernel)

def cell2134 : QuadraticCell :=
  ⟨96, ![1, 28, 30, 42, 42], ![9, 171, 183, 255, 255], 3272493/10^8, 273250332/10^8⟩
theorem cell2134_ok : cell2134.linearCheck = true ∨ cell2134.check = true :=
  Or.inl (by decide +kernel)

def cell2135 : QuadraticCell :=
  ⟨96, ![1, 28, 30, 42, 43], ![9, 171, 183, 255, 261], 3272493/10^8, 267662204/10^8⟩
theorem cell2135_ok : cell2135.linearCheck = true ∨ cell2135.check = true :=
  Or.inl (by decide +kernel)

def cell2136 : QuadraticCell :=
  ⟨96, ![1, 28, 30, 43, 43], ![9, 171, 183, 261, 261], 3272493/10^8, 262118312/10^8⟩
theorem cell2136_ok : cell2136.linearCheck = true ∨ cell2136.check = true :=
  Or.inl (by decide +kernel)

def cell2137 : QuadraticCell :=
  ⟨96, ![1, 28, 30, 82, 84], ![9, 171, 183, 495, 507], 3272493/10^8, 270481647/10^8⟩
theorem cell2137_ok : cell2137.linearCheck = true ∨ cell2137.check = true :=
  Or.inl (by decide +kernel)

def cell2138 : QuadraticCell :=
  ⟨96, ![1, 28, 30, 82, 85], ![9, 171, 183, 495, 513], 3272493/10^8, 275674678/10^8⟩
theorem cell2138_ok : cell2138.linearCheck = true ∨ cell2138.check = true :=
  Or.inl (by decide +kernel)

def cell2139 : QuadraticCell :=
  ⟨96, ![1, 28, 30, 83, 84], ![9, 171, 183, 501, 507], 3272493/10^8, 276145716/10^8⟩
theorem cell2139_ok : cell2139.linearCheck = true ∨ cell2139.check = true :=
  Or.inl (by decide +kernel)

def cell2140 : QuadraticCell :=
  ⟨96, ![1, 28, 30, 83, 85], ![9, 171, 183, 501, 513], 3272493/10^8, 281385099/10^8⟩
theorem cell2140_ok : cell2140.linearCheck = true ∨ cell2140.check = true :=
  Or.inl (by decide +kernel)

def cell2141 : QuadraticCell :=
  ⟨96, ![1, 28, 31, 42, 42], ![9, 171, 189, 255, 255], 3272493/10^8, 271741053/10^8⟩
theorem cell2141_ok : cell2141.linearCheck = true ∨ cell2141.check = true :=
  Or.inl (by decide +kernel)

def cell2142 : QuadraticCell :=
  ⟨96, ![1, 28, 31, 42, 43], ![9, 171, 189, 255, 261], 3272493/10^8, 266234990/10^8⟩
theorem cell2142_ok : cell2142.linearCheck = true ∨ cell2142.check = true :=
  Or.inl (by decide +kernel)

def cell2143 : QuadraticCell :=
  ⟨96, ![1, 28, 31, 43, 43], ![9, 171, 189, 261, 261], 3272493/10^8, 260776884/10^8⟩
theorem cell2143_ok : cell2143.linearCheck = true ∨ cell2143.check = true :=
  Or.inr (by decide +kernel)

def cell2144 : QuadraticCell :=
  ⟨96, ![1, 28, 31, 82, 84], ![9, 171, 189, 495, 507], 3272493/10^8, 264178453/10^8⟩
theorem cell2144_ok : cell2144.linearCheck = true ∨ cell2144.check = true :=
  Or.inl (by decide +kernel)

def cell2145 : QuadraticCell :=
  ⟨96, ![1, 28, 31, 82, 85], ![9, 171, 189, 495, 513], 3272493/10^8, 269346131/10^8⟩
theorem cell2145_ok : cell2145.linearCheck = true ∨ cell2145.check = true :=
  Or.inl (by decide +kernel)

def cell2146 : QuadraticCell :=
  ⟨96, ![1, 28, 31, 83, 84], ![9, 171, 189, 501, 507], 3272493/10^8, 269821544/10^8⟩
theorem cell2146_ok : cell2146.linearCheck = true ∨ cell2146.check = true :=
  Or.inl (by decide +kernel)

def cell2147 : QuadraticCell :=
  ⟨96, ![1, 28, 31, 83, 85], ![9, 171, 189, 501, 513], 3272493/10^8, 275037559/10^8⟩
theorem cell2147_ok : cell2147.linearCheck = true ∨ cell2147.check = true :=
  Or.inl (by decide +kernel)

def cell2148 : QuadraticCell :=
  ⟨96, ![1, 29, 30, 42, 42], ![9, 177, 183, 255, 255], 3272493/10^8, 272586718/10^8⟩
theorem cell2148_ok : cell2148.linearCheck = true ∨ cell2148.check = true :=
  Or.inl (by decide +kernel)

def cell2149 : QuadraticCell :=
  ⟨96, ![1, 29, 30, 42, 43], ![9, 177, 183, 255, 261], 3272493/10^8, 267082321/10^8⟩
theorem cell2149_ok : cell2149.linearCheck = true ∨ cell2149.check = true :=
  Or.inl (by decide +kernel)

def cell2150 : QuadraticCell :=
  ⟨96, ![1, 29, 30, 43, 43], ![9, 177, 183, 261, 261], 3272493/10^8, 261625795/10^8⟩
theorem cell2150_ok : cell2150.linearCheck = true ∨ cell2150.check = true :=
  Or.inl (by decide +kernel)

def cell2151 : QuadraticCell :=
  ⟨96, ![1, 29, 30, 82, 84], ![9, 177, 183, 495, 507], 3272493/10^8, 264001443/10^8⟩
theorem cell2151_ok : cell2151.linearCheck = true ∨ cell2151.check = true :=
  Or.inl (by decide +kernel)

def cell2152 : QuadraticCell :=
  ⟨96, ![1, 29, 30, 82, 85], ![9, 177, 183, 495, 513], 3272493/10^8, 269181723/10^8⟩
theorem cell2152_ok : cell2152.linearCheck = true ∨ cell2152.check = true :=
  Or.inl (by decide +kernel)

def cell2153 : QuadraticCell :=
  ⟨96, ![1, 29, 30, 83, 84], ![9, 177, 183, 501, 507], 3272493/10^8, 269654916/10^8⟩
theorem cell2153_ok : cell2153.linearCheck = true ∨ cell2153.check = true :=
  Or.inl (by decide +kernel)

def cell2154 : QuadraticCell :=
  ⟨96, ![1, 29, 30, 83, 85], ![9, 177, 183, 501, 513], 3272493/10^8, 274883106/10^8⟩
theorem cell2154_ok : cell2154.linearCheck = true ∨ cell2154.check = true :=
  Or.inl (by decide +kernel)

def cell2155 : QuadraticCell :=
  ⟨96, ![1, 29, 31, 42, 42], ![9, 177, 189, 255, 255], 3272493/10^8, 271230318/10^8⟩
theorem cell2155_ok : cell2155.linearCheck = true ∨ cell2155.check = true :=
  Or.inl (by decide +kernel)

def cell2156 : QuadraticCell :=
  ⟨96, ![1, 29, 31, 42, 43], ![9, 177, 189, 255, 261], 3272493/10^8, 265811759/10^8⟩
theorem cell2156_ok : cell2156.linearCheck = true ∨ cell2156.check = true :=
  Or.inl (by decide +kernel)

def cell2157 : QuadraticCell :=
  ⟨96, ![1, 29, 31, 43, 43], ![9, 177, 189, 261, 261], 3272493/10^8, 260444890/10^8⟩
theorem cell2157_ok : cell2157.linearCheck = true ∨ cell2157.check = true :=
  Or.inr (by decide +kernel)

def cell2158 : QuadraticCell :=
  ⟨96, ![1, 29, 31, 82, 85], ![9, 177, 189, 495, 513], 3272493/10^8, 262858365/10^8⟩
theorem cell2158_ok : cell2158.linearCheck = true ∨ cell2158.check = true :=
  Or.inl (by decide +kernel)

def cell2159 : QuadraticCell :=
  ⟨96, ![1, 29, 31, 83, 84], ![9, 177, 189, 501, 507], 3272493/10^8, 263336083/10^8⟩
theorem cell2159_ok : cell2159.linearCheck = true ∨ cell2159.check = true :=
  Or.inl (by decide +kernel)

def cell2160 : QuadraticCell :=
  ⟨96, ![1, 29, 31, 83, 85], ![9, 177, 189, 501, 513], 3272493/10^8, 268539973/10^8⟩
theorem cell2160_ok : cell2160.linearCheck = true ∨ cell2160.check = true :=
  Or.inl (by decide +kernel)

def cell2161 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 40, 44], ![9, 183, 183, 243, 267], 3272493/10^8, 270660270/10^8⟩
theorem cell2161_ok : cell2161.linearCheck = true ∨ cell2161.check = true :=
  Or.inl (by decide +kernel)

def cell2162 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 40, 45], ![9, 183, 183, 243, 273], 3272493/10^8, 264790822/10^8⟩
theorem cell2162_ok : cell2162.linearCheck = true ∨ cell2162.check = true :=
  Or.inl (by decide +kernel)

def cell2163 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 41, 44], ![9, 183, 183, 249, 267], 3272493/10^8, 265751129/10^8⟩
theorem cell2163_ok : cell2163.linearCheck = true ∨ cell2163.check = true :=
  Or.inl (by decide +kernel)

def cell2164 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 41, 45], ![9, 183, 183, 249, 273], 3272493/10^8, 259929961/10^8⟩
theorem cell2164_ok : cell2164.linearCheck = true ∨ cell2164.check = true :=
  Or.inr (by decide +kernel)

def cell2165 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 42, 42], ![9, 183, 183, 255, 255], 3272493/10^8, 271652776/10^8⟩
theorem cell2165_ok : cell2165.linearCheck = true ∨ cell2165.check = true :=
  Or.inl (by decide +kernel)

def cell2166 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 42, 43], ![9, 183, 183, 255, 261], 3272493/10^8, 266235134/10^8⟩
theorem cell2166_ok : cell2166.linearCheck = true ∨ cell2166.check = true :=
  Or.inl (by decide +kernel)

def cell2167 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 42, 44], ![9, 183, 183, 255, 267], 3272493/10^8, 260633353/10^8⟩
theorem cell2167_ok : cell2167.linearCheck = true ∨ cell2167.check = true :=
  Or.inr (by decide +kernel)

def cell2168 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 43, 43], ![9, 183, 183, 261, 261], 3272493/10^8, 260869134/10^8⟩
theorem cell2168_ok : cell2168.linearCheck = true ∨ cell2168.check = true :=
  Or.inr (by decide +kernel)

def cell2169 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 82, 85], ![9, 183, 183, 495, 513], 3272493/10^8, 262760752/10^8⟩
theorem cell2169_ok : cell2169.linearCheck = true ∨ cell2169.check = true :=
  Or.inl (by decide +kernel)

def cell2170 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 83, 84], ![9, 183, 183, 501, 507], 3272493/10^8, 263237344/10^8⟩
theorem cell2170_ok : cell2170.linearCheck = true ∨ cell2170.check = true :=
  Or.inl (by decide +kernel)

def cell2171 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 83, 85], ![9, 183, 183, 501, 513], 3272493/10^8, 268447456/10^8⟩
theorem cell2171_ok : cell2171.linearCheck = true ∨ cell2171.check = true :=
  Or.inl (by decide +kernel)

def cell2172 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 84, 84], ![9, 183, 183, 507, 507], 3272493/10^8, 268692887/10^8⟩
theorem cell2172_ok : cell2172.linearCheck = true ∨ cell2172.check = true :=
  Or.inl (by decide +kernel)

def cell2173 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 84, 85], ![9, 183, 183, 507, 513], 3272493/10^8, 273955224/10^8⟩
theorem cell2173_ok : cell2173.linearCheck = true ∨ cell2173.check = true :=
  Or.inl (by decide +kernel)

def cell2174 : QuadraticCell :=
  ⟨96, ![1, 30, 30, 85, 85], ![9, 183, 183, 513, 513], 3272493/10^8, 279271740/10^8⟩
theorem cell2174_ok : cell2174.linearCheck = true ∨ cell2174.check = true :=
  Or.inl (by decide +kernel)

def cell2175 : QuadraticCell :=
  ⟨96, ![1, 30, 31, 40, 44], ![9, 183, 189, 243, 267], 3272493/10^8, 269424387/10^8⟩
theorem cell2175_ok : cell2175.linearCheck = true ∨ cell2175.check = true :=
  Or.inl (by decide +kernel)

def cell2176 : QuadraticCell :=
  ⟨96, ![1, 30, 31, 40, 45], ![9, 183, 189, 243, 273], 3272493/10^8, 263626314/10^8⟩
theorem cell2176_ok : cell2176.linearCheck = true ∨ cell2176.check = true :=
  Or.inl (by decide +kernel)

def cell2177 : QuadraticCell :=
  ⟨96, ![1, 30, 31, 41, 44], ![9, 183, 189, 249, 267], 3272493/10^8, 264620721/10^8⟩
theorem cell2177_ok : cell2177.linearCheck = true ∨ cell2177.check = true :=
  Or.inl (by decide +kernel)

def cell2178 : QuadraticCell :=
  ⟨96, ![1, 30, 31, 41, 45], ![9, 183, 189, 249, 273], 3272493/10^8, 258874843/10^8⟩
theorem cell2178_ok : cell2178.linearCheck = true ∨ cell2178.check = true :=
  Or.inr (by decide +kernel)

def cell2179 : QuadraticCell :=
  ⟨96, ![1, 30, 31, 42, 42], ![9, 183, 189, 255, 255], 3272493/10^8, 270449730/10^8⟩
theorem cell2179_ok : cell2179.linearCheck = true ∨ cell2179.check = true :=
  Or.inl (by decide +kernel)

def cell2180 : QuadraticCell :=
  ⟨96, ![1, 30, 31, 42, 43], ![9, 183, 189, 255, 261], 3272493/10^8, 265121729/10^8⟩
theorem cell2180_ok : cell2180.linearCheck = true ∨ cell2180.check = true :=
  Or.inl (by decide +kernel)

def cell2181 : QuadraticCell :=
  ⟨96, ![1, 30, 31, 42, 44], ![9, 183, 189, 255, 267], 3272493/10^8, 259604695/10^8⟩
theorem cell2181_ok : cell2181.linearCheck = true ∨ cell2181.check = true :=
  Or.inr (by decide +kernel)

def cell2182 : QuadraticCell :=
  ⟨96, ![1, 30, 31, 43, 43], ![9, 183, 189, 261, 261], 3272493/10^8, 259849281/10^8⟩
theorem cell2182_ok : cell2182.linearCheck = true ∨ cell2182.check = true :=
  Or.inr (by decide +kernel)

def cell2183 : QuadraticCell :=
  ⟨96, ![1, 30, 31, 83, 85], ![9, 183, 189, 501, 513], 3272493/10^8, 262111601/10^8⟩
theorem cell2183_ok : cell2183.linearCheck = true ∨ cell2183.check = true :=
  Or.inl (by decide +kernel)

def cell2184 : QuadraticCell :=
  ⟨96, ![1, 30, 31, 84, 84], ![9, 183, 189, 507, 507], 3272493/10^8, 262359198/10^8⟩
theorem cell2184_ok : cell2184.linearCheck = true ∨ cell2184.check = true :=
  Or.inl (by decide +kernel)

def cell2185 : QuadraticCell :=
  ⟨96, ![1, 30, 31, 84, 85], ![9, 183, 189, 507, 513], 3272493/10^8, 267598247/10^8⟩
theorem cell2185_ok : cell2185.linearCheck = true ∨ cell2185.check = true :=
  Or.inl (by decide +kernel)

def cell2186 : QuadraticCell :=
  ⟨96, ![1, 30, 31, 85, 85], ![9, 183, 189, 513, 513], 3272493/10^8, 272893639/10^8⟩
theorem cell2186_ok : cell2186.linearCheck = true ∨ cell2186.check = true :=
  Or.inl (by decide +kernel)

def cell2187 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 42, 42], ![9, 183, 195, 255, 255], 3272493/10^8, 268979162/10^8⟩
theorem cell2187_ok : cell2187.linearCheck = true ∨ cell2187.check = true :=
  Or.inl (by decide +kernel)

def cell2188 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 42, 43], ![9, 183, 195, 255, 261], 3272493/10^8, 263743538/10^8⟩
theorem cell2188_ok : cell2188.linearCheck = true ∨ cell2188.check = true :=
  Or.inl (by decide +kernel)

def cell2189 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 42, 44], ![9, 183, 195, 255, 267], 3272493/10^8, 258314303/10^8⟩
theorem cell2189_ok : cell2189.linearCheck = true ∨ cell2189.check = true :=
  Or.inr (by decide +kernel)

def cell2190 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 43, 43], ![9, 183, 195, 261, 261], 3272493/10^8, 258567518/10^8⟩
theorem cell2190_ok : cell2190.linearCheck = true ∨ cell2190.check = true :=
  Or.inr (by decide +kernel)

def cell2191 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 44, 47], ![9, 183, 195, 267, 285], 3272493/10^8, 230864566/10^8⟩
theorem cell2191_ok : cell2191.linearCheck = true ∨ cell2191.check = true :=
  Or.inr (by decide +kernel)

def cell2192 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 45, 46], ![9, 183, 195, 273, 279], 3272493/10^8, 231306021/10^8⟩
theorem cell2192_ok : cell2192.linearCheck = true ∨ cell2192.check = true :=
  Or.inr (by decide +kernel)

def cell2193 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 45, 47], ![9, 183, 195, 273, 285], 3272493/10^8, 225515754/10^8⟩
theorem cell2193_ok : cell2193.linearCheck = true ∨ cell2193.check = true :=
  Or.inl (by decide +kernel)

def cell2194 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 82, 87], ![9, 183, 195, 495, 525], 3272493/10^8, 259840824/10^8⟩
theorem cell2194_ok : cell2194.linearCheck = true ∨ cell2194.check = true :=
  Or.inr (by decide +kernel)

def cell2195 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 83, 86], ![9, 183, 195, 501, 519], 3272493/10^8, 260857498/10^8⟩
theorem cell2195_ok : cell2195.linearCheck = true ∨ cell2195.check = true :=
  Or.inr (by decide +kernel)

def cell2196 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 83, 87], ![9, 183, 195, 501, 525], 3272493/10^8, 265590056/10^8⟩
theorem cell2196_ok : cell2196.linearCheck = true ∨ cell2196.check = true :=
  Or.inl (by decide +kernel)

def cell2197 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 84, 85], ![9, 183, 195, 507, 513], 3272493/10^8, 261369638/10^8⟩
theorem cell2197_ok : cell2197.linearCheck = true ∨ cell2197.check = true :=
  Or.inl (by decide +kernel)

def cell2198 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 84, 86], ![9, 183, 195, 507, 519], 3272493/10^8, 266374079/10^8⟩
theorem cell2198_ok : cell2198.linearCheck = true ∨ cell2198.check = true :=
  Or.inl (by decide +kernel)

def cell2199 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 84, 87], ![9, 183, 195, 507, 525], 3272493/10^8, 271165246/10^8⟩
theorem cell2199_ok : cell2199.linearCheck = true ∨ cell2199.check = true :=
  Or.inl (by decide +kernel)

def cell2200 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 85, 85], ![9, 183, 195, 513, 513], 3272493/10^8, 266636655/10^8⟩
theorem cell2200_ok : cell2200.linearCheck = true ∨ cell2200.check = true :=
  Or.inl (by decide +kernel)

def cell2201 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 85, 86], ![9, 183, 195, 513, 519], 3272493/10^8, 271701358/10^8⟩
theorem cell2201_ok : cell2201.linearCheck = true ∨ cell2201.check = true :=
  Or.inl (by decide +kernel)

def cell2202 : QuadraticCell :=
  ⟨96, ![1, 30, 32, 85, 87], ![9, 183, 195, 513, 525], 3272493/10^8, 276553754/10^8⟩
theorem cell2202_ok : cell2202.linearCheck = true ∨ cell2202.check = true :=
  Or.inl (by decide +kernel)

def cell2203 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 42, 42], ![9, 183, 201, 255, 255], 3272493/10^8, 267243008/10^8⟩
theorem cell2203_ok : cell2203.linearCheck = true ∨ cell2203.check = true :=
  Or.inl (by decide +kernel)

def cell2204 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 42, 43], ![9, 183, 201, 255, 261], 3272493/10^8, 262102337/10^8⟩
theorem cell2204_ok : cell2204.linearCheck = true ∨ cell2204.check = true :=
  Or.inl (by decide +kernel)

def cell2205 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 42, 44], ![9, 183, 201, 255, 267], 3272493/10^8, 256763803/10^8⟩
theorem cell2205_ok : cell2205.linearCheck = true ∨ cell2205.check = true :=
  Or.inr (by decide +kernel)

def cell2206 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 43, 43], ![9, 183, 201, 261, 261], 3272493/10^8, 257025462/10^8⟩
theorem cell2206_ok : cell2206.linearCheck = true ∨ cell2206.check = true :=
  Or.inr (by decide +kernel)

def cell2207 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 43, 47], ![9, 183, 201, 261, 285], 3272493/10^8, 234831497/10^8⟩
theorem cell2207_ok : cell2207.linearCheck = true ∨ cell2207.check = true :=
  Or.inr (by decide +kernel)

def cell2208 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 44, 47], ![9, 183, 201, 267, 285], 3272493/10^8, 229785373/10^8⟩
theorem cell2208_ok : cell2208.linearCheck = true ∨ cell2208.check = true :=
  Or.inr (by decide +kernel)

def cell2209 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 45, 46], ![9, 183, 201, 273, 279], 3272493/10^8, 230247188/10^8⟩
theorem cell2209_ok : cell2209.linearCheck = true ∨ cell2209.check = true :=
  Or.inr (by decide +kernel)

def cell2210 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 45, 47], ![9, 183, 201, 273, 285], 3272493/10^8, 224545727/10^8⟩
theorem cell2210_ok : cell2210.linearCheck = true ∨ cell2210.check = true :=
  Or.inl (by decide +kernel)

def cell2211 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 82, 82], ![9, 183, 201, 495, 495], 3272493/10^8, 228547734/10^8⟩
theorem cell2211_ok : cell2211.linearCheck = true ∨ cell2211.check = true :=
  Or.inl (by decide +kernel)

def cell2212 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 83, 87], ![9, 183, 201, 501, 525], 3272493/10^8, 259478583/10^8⟩
theorem cell2212_ok : cell2212.linearCheck = true ∨ cell2212.check = true :=
  Or.inr (by decide +kernel)

def cell2213 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 84, 86], ![9, 183, 201, 507, 519], 3272493/10^8, 260271654/10^8⟩
theorem cell2213_ok : cell2213.linearCheck = true ∨ cell2213.check = true :=
  Or.inr (by decide +kernel)

def cell2214 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 84, 87], ![9, 183, 201, 507, 525], 3272493/10^8, 265023869/10^8⟩
theorem cell2214_ok : cell2214.linearCheck = true ∨ cell2214.check = true :=
  Or.inl (by decide +kernel)

def cell2215 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 85, 85], ![9, 183, 201, 513, 513], 3272493/10^8, 260537258/10^8⟩
theorem cell2215_ok : cell2215.linearCheck = true ∨ cell2215.check = true :=
  Or.inr (by decide +kernel)

def cell2216 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 85, 86], ![9, 183, 201, 513, 519], 3272493/10^8, 265565598/10^8⟩
theorem cell2216_ok : cell2216.linearCheck = true ∨ cell2216.check = true :=
  Or.inl (by decide +kernel)

def cell2217 : QuadraticCell :=
  ⟨96, ![1, 30, 33, 85, 87], ![9, 183, 201, 513, 525], 3272493/10^8, 270381794/10^8⟩
theorem cell2217_ok : cell2217.linearCheck = true ∨ cell2217.check = true :=
  Or.inl (by decide +kernel)

def cell2218 : QuadraticCell :=
  ⟨96, ![1, 31, 31, 40, 44], ![9, 189, 189, 243, 267], 3272493/10^8, 268342433/10^8⟩
theorem cell2218_ok : cell2218.linearCheck = true ∨ cell2218.check = true :=
  Or.inl (by decide +kernel)

def cell2219 : QuadraticCell :=
  ⟨96, ![1, 31, 31, 40, 45], ![9, 189, 189, 243, 273], 3272493/10^8, 262619746/10^8⟩
theorem cell2219_ok : cell2219.linearCheck = true ∨ cell2219.check = true :=
  Or.inl (by decide +kernel)

def cell2220 : QuadraticCell :=
  ⟨96, ![1, 31, 31, 41, 44], ![9, 189, 189, 249, 267], 3272493/10^8, 263647933/10^8⟩
theorem cell2220_ok : cell2220.linearCheck = true ∨ cell2220.check = true :=
  Or.inl (by decide +kernel)

def cell2221 : QuadraticCell :=
  ⟨96, ![1, 31, 31, 41, 45], ![9, 189, 189, 249, 273], 3272493/10^8, 257981447/10^8⟩
theorem cell2221_ok : cell2221.linearCheck = true ∨ cell2221.check = true :=
  Or.inr (by decide +kernel)

def cell2222 : QuadraticCell :=
  ⟨96, ![1, 31, 31, 42, 42], ![9, 189, 189, 255, 255], 3272493/10^8, 269400308/10^8⟩
theorem cell2222_ok : cell2222.linearCheck = true ∨ cell2222.check = true :=
  Or.inl (by decide +kernel)

def cell2223 : QuadraticCell :=
  ⟨96, ![1, 31, 31, 42, 43], ![9, 189, 189, 255, 261], 3272493/10^8, 264165780/10^8⟩
theorem cell2223_ok : cell2223.linearCheck = true ∨ cell2223.check = true :=
  Or.inl (by decide +kernel)

def cell2224 : QuadraticCell :=
  ⟨96, ![1, 31, 31, 42, 44], ![9, 189, 189, 255, 267], 3272493/10^8, 258737501/10^8⟩
theorem cell2224_ok : cell2224.linearCheck = true ∨ cell2224.check = true :=
  Or.inr (by decide +kernel)

def cell2225 : QuadraticCell :=
  ⟨96, ![1, 31, 31, 43, 43], ![9, 189, 189, 261, 261], 3272493/10^8, 258990803/10^8⟩
theorem cell2225_ok : cell2225.linearCheck = true ∨ cell2225.check = true :=
  Or.inr (by decide +kernel)

def cell2226 : QuadraticCell :=
  ⟨96, ![1, 31, 31, 84, 85], ![9, 189, 189, 507, 513], 3272493/10^8, 261250497/10^8⟩
theorem cell2226_ok : cell2226.linearCheck = true ∨ cell2226.check = true :=
  Or.inr (by decide +kernel)

def cell2227 : QuadraticCell :=
  ⟨96, ![1, 31, 31, 85, 85], ![9, 189, 189, 513, 513], 3272493/10^8, 266523572/10^8⟩
theorem cell2227_ok : cell2227.linearCheck = true ∨ cell2227.check = true :=
  Or.inl (by decide +kernel)

def cell2228 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 42, 42], ![9, 189, 195, 255, 255], 3272493/10^8, 268083417/10^8⟩
theorem cell2228_ok : cell2228.linearCheck = true ∨ cell2228.check = true :=
  Or.inl (by decide +kernel)

def cell2229 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 42, 43], ![9, 189, 195, 255, 261], 3272493/10^8, 262945130/10^8⟩
theorem cell2229_ok : cell2229.linearCheck = true ∨ cell2229.check = true :=
  Or.inl (by decide +kernel)

def cell2230 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 42, 44], ![9, 189, 195, 255, 267], 3272493/10^8, 257608686/10^8⟩
theorem cell2230_ok : cell2230.linearCheck = true ∨ cell2230.check = true :=
  Or.inr (by decide +kernel)

def cell2231 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 43, 43], ![9, 189, 195, 261, 261], 3272493/10^8, 257870526/10^8⟩
theorem cell2231_ok : cell2231.linearCheck = true ∨ cell2231.check = true :=
  Or.inr (by decide +kernel)

def cell2232 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 44, 47], ![9, 189, 195, 267, 285], 3272493/10^8, 230638179/10^8⟩
theorem cell2232_ok : cell2232.linearCheck = true ∨ cell2232.check = true :=
  Or.inr (by decide +kernel)

def cell2233 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 45, 46], ![9, 189, 195, 273, 279], 3272493/10^8, 231100220/10^8⟩
theorem cell2233_ok : cell2233.linearCheck = true ∨ cell2233.check = true :=
  Or.inr (by decide +kernel)

def cell2234 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 45, 47], ![9, 189, 195, 273, 285], 3272493/10^8, 225399674/10^8⟩
theorem cell2234_ok : cell2234.linearCheck = true ∨ cell2234.check = true :=
  Or.inl (by decide +kernel)

def cell2235 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 82, 82], ![9, 189, 195, 495, 495], 3272493/10^8, 228213658/10^8⟩
theorem cell2235_ok : cell2235.linearCheck = true ∨ cell2235.check = true :=
  Or.inl (by decide +kernel)

def cell2236 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 83, 87], ![9, 189, 195, 501, 525], 3272493/10^8, 259223177/10^8⟩
theorem cell2236_ok : cell2236.linearCheck = true ∨ cell2236.check = true :=
  Or.inr (by decide +kernel)

def cell2237 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 84, 86], ![9, 189, 195, 507, 519], 3272493/10^8, 260013074/10^8⟩
theorem cell2237_ok : cell2237.linearCheck = true ∨ cell2237.check = true :=
  Or.inr (by decide +kernel)

def cell2238 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 84, 87], ![9, 189, 195, 507, 525], 3272493/10^8, 264779287/10^8⟩
theorem cell2238_ok : cell2238.linearCheck = true ∨ cell2238.check = true :=
  Or.inl (by decide +kernel)

def cell2239 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 85, 85], ![9, 189, 195, 513, 513], 3272493/10^8, 260277624/10^8⟩
theorem cell2239_ok : cell2239.linearCheck = true ∨ cell2239.check = true :=
  Or.inr (by decide +kernel)

def cell2240 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 85, 86], ![9, 189, 195, 513, 519], 3272493/10^8, 265318964/10^8⟩
theorem cell2240_ok : cell2240.linearCheck = true ∨ cell2240.check = true :=
  Or.inl (by decide +kernel)

def cell2241 : QuadraticCell :=
  ⟨96, ![1, 31, 32, 85, 87], ![9, 189, 195, 513, 525], 3272493/10^8, 270148728/10^8⟩
theorem cell2241_ok : cell2241.linearCheck = true ∨ cell2241.check = true :=
  Or.inl (by decide +kernel)

def cell2242 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 42, 42], ![9, 189, 201, 255, 255], 3272493/10^8, 266500778/10^8⟩
theorem cell2242_ok : cell2242.linearCheck = true ∨ cell2242.check = true :=
  Or.inl (by decide +kernel)

def cell2243 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 42, 43], ![9, 189, 201, 255, 261], 3272493/10^8, 261461342/10^8⟩
theorem cell2243_ok : cell2243.linearCheck = true ∨ cell2243.check = true :=
  Or.inl (by decide +kernel)

def cell2244 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 42, 44], ![9, 189, 201, 255, 267], 3272493/10^8, 256219665/10^8⟩
theorem cell2244_ok : cell2244.linearCheck = true ∨ cell2244.check = true :=
  Or.inr (by decide +kernel)

def cell2245 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 43, 43], ![9, 189, 201, 261, 261], 3272493/10^8, 256489853/10^8⟩
theorem cell2245_ok : cell2245.linearCheck = true ∨ cell2245.check = true :=
  Or.inr (by decide +kernel)

def cell2246 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 43, 47], ![9, 189, 201, 261, 285], 3272493/10^8, 234669546/10^8⟩
theorem cell2246_ok : cell2246.linearCheck = true ∨ cell2246.check = true :=
  Or.inr (by decide +kernel)

def cell2247 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 44, 47], ![9, 189, 201, 267, 285], 3272493/10^8, 229742790/10^8⟩
theorem cell2247_ok : cell2247.linearCheck = true ∨ cell2247.check = true :=
  Or.inr (by decide +kernel)

def cell2248 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 45, 46], ![9, 189, 201, 273, 279], 3272493/10^8, 230224922/10^8⟩
theorem cell2248_ok : cell2248.linearCheck = true ∨ cell2248.check = true :=
  Or.inr (by decide +kernel)

def cell2249 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 45, 47], ![9, 189, 201, 273, 285], 3272493/10^8, 224618236/10^8⟩
theorem cell2249_ok : cell2249.linearCheck = true ∨ cell2249.check = true :=
  Or.inl (by decide +kernel)

def cell2250 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 82, 82], ![9, 189, 201, 495, 495], 3272493/10^8, 222383018/10^8⟩
theorem cell2250_ok : cell2250.linearCheck = true ∨ cell2250.check = true :=
  Or.inl (by decide +kernel)

def cell2251 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 82, 83], ![9, 189, 201, 495, 501], 3272493/10^8, 227782045/10^8⟩
theorem cell2251_ok : cell2251.linearCheck = true ∨ cell2251.check = true :=
  Or.inl (by decide +kernel)

def cell2252 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 84, 87], ![9, 189, 201, 507, 525], 3272493/10^8, 258650423/10^8⟩
theorem cell2252_ok : cell2252.linearCheck = true ∨ cell2252.check = true :=
  Or.inr (by decide +kernel)

def cell2253 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 85, 86], ![9, 189, 201, 513, 519], 3272493/10^8, 259195915/10^8⟩
theorem cell2253_ok : cell2253.linearCheck = true ∨ cell2253.check = true :=
  Or.inr (by decide +kernel)

def cell2254 : QuadraticCell :=
  ⟨96, ![1, 31, 33, 85, 87], ![9, 189, 201, 513, 525], 3272493/10^8, 263987842/10^8⟩
theorem cell2254_ok : cell2254.linearCheck = true ∨ cell2254.check = true :=
  Or.inl (by decide +kernel)

def cell2255 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 42, 42], ![9, 195, 195, 255, 255], 3272493/10^8, 266920501/10^8⟩
theorem cell2255_ok : cell2255.linearCheck = true ∨ cell2255.check = true :=
  Or.inl (by decide +kernel)

def cell2256 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 42, 43], ![9, 195, 195, 255, 261], 3272493/10^8, 261882353/10^8⟩
theorem cell2256_ok : cell2256.linearCheck = true ∨ cell2256.check = true :=
  Or.inl (by decide +kernel)

def cell2257 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 42, 44], ![9, 195, 195, 255, 267], 3272493/10^8, 256641812/10^8⟩
theorem cell2257_ok : cell2257.linearCheck = true ∨ cell2257.check = true :=
  Or.inr (by decide +kernel)

def cell2258 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 43, 43], ![9, 195, 195, 261, 261], 3272493/10^8, 256912092/10^8⟩
theorem cell2258_ok : cell2258.linearCheck = true ∨ cell2258.check = true :=
  Or.inr (by decide +kernel)

def cell2259 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 43, 47], ![9, 195, 195, 261, 285], 3272493/10^8, 235095225/10^8⟩
theorem cell2259_ok : cell2259.linearCheck = true ∨ cell2259.check = true :=
  Or.inr (by decide +kernel)

def cell2260 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 44, 47], ![9, 195, 195, 267, 285], 3272493/10^8, 230169259/10^8⟩
theorem cell2260_ok : cell2260.linearCheck = true ∨ cell2260.check = true :=
  Or.inr (by decide +kernel)

def cell2261 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 45, 46], ![9, 195, 195, 273, 279], 3272493/10^8, 230651507/10^8⟩
theorem cell2261_ok : cell2261.linearCheck = true ∨ cell2261.check = true :=
  Or.inr (by decide +kernel)

def cell2262 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 45, 47], ![9, 195, 195, 273, 285], 3272493/10^8, 225045328/10^8⟩
theorem cell2262_ok : cell2262.linearCheck = true ∨ cell2262.check = true :=
  Or.inl (by decide +kernel)

def cell2263 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 82, 82], ![9, 195, 195, 495, 495], 3272493/10^8, 222198976/10^8⟩
theorem cell2263_ok : cell2263.linearCheck = true ∨ cell2263.check = true :=
  Or.inl (by decide +kernel)

def cell2264 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 82, 83], ![9, 195, 195, 495, 501], 3272493/10^8, 227604373/10^8⟩
theorem cell2264_ok : cell2264.linearCheck = true ∨ cell2264.check = true :=
  Or.inl (by decide +kernel)

def cell2265 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 82, 84], ![9, 195, 195, 495, 507], 3272493/10^8, 232823905/10^8⟩
theorem cell2265_ok : cell2265.linearCheck = true ∨ cell2265.check = true :=
  Or.inr (by decide +kernel)

def cell2266 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 84, 87], ![9, 195, 195, 507, 525], 3272493/10^8, 258512097/10^8⟩
theorem cell2266_ok : cell2266.linearCheck = true ∨ cell2266.check = true :=
  Or.inr (by decide +kernel)

def cell2267 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 85, 86], ![9, 195, 195, 513, 519], 3272493/10^8, 259056557/10^8⟩
theorem cell2267_ok : cell2267.linearCheck = true ∨ cell2267.check = true :=
  Or.inr (by decide +kernel)

def cell2268 : QuadraticCell :=
  ⟨96, ![1, 32, 32, 85, 87], ![9, 195, 195, 513, 525], 3272493/10^8, 263855397/10^8⟩
theorem cell2268_ok : cell2268.linearCheck = true ∨ cell2268.check = true :=
  Or.inl (by decide +kernel)

def cell2269 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 42, 42], ![9, 195, 201, 255, 255], 3272493/10^8, 265491921/10^8⟩
theorem cell2269_ok : cell2269.linearCheck = true ∨ cell2269.check = true :=
  Or.inl (by decide +kernel)

def cell2270 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 42, 43], ![9, 195, 201, 255, 261], 3272493/10^8, 260556555/10^8⟩
theorem cell2270_ok : cell2270.linearCheck = true ∨ cell2270.check = true :=
  Or.inr (by decide +kernel)

def cell2271 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 42, 44], ![9, 195, 201, 255, 267], 3272493/10^8, 255414880/10^8⟩
theorem cell2271_ok : cell2271.linearCheck = true ∨ cell2271.check = true :=
  Or.inr (by decide +kernel)

def cell2272 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 43, 43], ![9, 195, 201, 261, 261], 3272493/10^8, 255693410/10^8⟩
theorem cell2272_ok : cell2272.linearCheck = true ∨ cell2272.check = true :=
  Or.inr (by decide +kernel)

def cell2273 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 43, 47], ![9, 195, 201, 261, 285], 3272493/10^8, 234261851/10^8⟩
theorem cell2273_ok : cell2273.linearCheck = true ∨ cell2273.check = true :=
  Or.inr (by decide +kernel)

def cell2274 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 44, 46], ![9, 195, 201, 267, 279], 3272493/10^8, 235028976/10^8⟩
theorem cell2274_ok : cell2274.linearCheck = true ∨ cell2274.check = true :=
  Or.inr (by decide +kernel)

def cell2275 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 44, 47], ![9, 195, 201, 267, 285], 3272493/10^8, 229458335/10^8⟩
theorem cell2275_ok : cell2275.linearCheck = true ∨ cell2275.check = true :=
  Or.inr (by decide +kernel)

def cell2276 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 45, 45], ![9, 195, 201, 273, 273], 3272493/10^8, 235286050/10^8⟩
theorem cell2276_ok : cell2276.linearCheck = true ∨ cell2276.check = true :=
  Or.inr (by decide +kernel)

def cell2277 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 45, 46], ![9, 195, 201, 273, 279], 3272493/10^8, 229960388/10^8⟩
theorem cell2277_ok : cell2277.linearCheck = true ∨ cell2277.check = true :=
  Or.inr (by decide +kernel)

def cell2278 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 45, 47], ![9, 195, 201, 273, 285], 3272493/10^8, 224453109/10^8⟩
theorem cell2278_ok : cell2278.linearCheck = true ∨ cell2278.check = true :=
  Or.inl (by decide +kernel)

def cell2279 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 82, 82], ![9, 195, 201, 495, 495], 3272493/10^8, 216403737/10^8⟩
theorem cell2279_ok : cell2279.linearCheck = true ∨ cell2279.check = true :=
  Or.inl (by decide +kernel)

def cell2280 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 82, 83], ![9, 195, 201, 495, 501], 3272493/10^8, 221758953/10^8⟩
theorem cell2280_ok : cell2280.linearCheck = true ∨ cell2280.check = true :=
  Or.inl (by decide +kernel)

def cell2281 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 82, 84], ![9, 195, 201, 495, 507], 3272493/10^8, 226927865/10^8⟩
theorem cell2281_ok : cell2281.linearCheck = true ∨ cell2281.check = true :=
  Or.inl (by decide +kernel)

def cell2282 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 82, 85], ![9, 195, 201, 495, 513], 3272493/10^8, 231901518/10^8⟩
theorem cell2282_ok : cell2282.linearCheck = true ∨ cell2282.check = true :=
  Or.inr (by decide +kernel)

def cell2283 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 83, 83], ![9, 195, 201, 501, 501], 3272493/10^8, 227176433/10^8⟩
theorem cell2283_ok : cell2283.linearCheck = true ∨ cell2283.check = true :=
  Or.inl (by decide +kernel)

def cell2284 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 83, 84], ![9, 195, 201, 501, 507], 3272493/10^8, 232408722/10^8⟩
theorem cell2284_ok : cell2284.linearCheck = true ∨ cell2284.check = true :=
  Or.inr (by decide +kernel)

def cell2285 : QuadraticCell :=
  ⟨96, ![1, 32, 33, 85, 87], ![9, 195, 201, 513, 525], 3272493/10^8, 257709868/10^8⟩
theorem cell2285_ok : cell2285.linearCheck = true ∨ cell2285.check = true :=
  Or.inr (by decide +kernel)

def cell2286 : QuadraticCell :=
  ⟨96, ![1, 32, 34, 45, 45], ![9, 195, 207, 273, 273], 3272493/10^8, 234245275/10^8⟩
theorem cell2286_ok : cell2286.linearCheck = true ∨ cell2286.check = true :=
  Or.inr (by decide +kernel)

def cell2287 : QuadraticCell :=
  ⟨96, ![1, 32, 34, 84, 84], ![9, 195, 207, 507, 507], 3272493/10^8, 231947750/10^8⟩
theorem cell2287_ok : cell2287.linearCheck = true ∨ cell2287.check = true :=
  Or.inr (by decide +kernel)

def cell2288 : QuadraticCell :=
  ⟨96, ![1, 32, 35, 45, 45], ![9, 195, 213, 273, 273], 3272493/10^8, 232960070/10^8⟩
theorem cell2288_ok : cell2288.linearCheck = true ∨ cell2288.check = true :=
  Or.inr (by decide +kernel)

def cell2289 : QuadraticCell :=
  ⟨96, ![1, 32, 35, 84, 84], ![9, 195, 213, 507, 507], 3272493/10^8, 226455736/10^8⟩
theorem cell2289_ok : cell2289.linearCheck = true ∨ cell2289.check = true :=
  Or.inl (by decide +kernel)

def cell2290 : QuadraticCell :=
  ⟨96, ![1, 32, 35, 84, 85], ![9, 195, 213, 507, 513], 3272493/10^8, 231442695/10^8⟩
theorem cell2290_ok : cell2290.linearCheck = true ∨ cell2290.check = true :=
  Or.inr (by decide +kernel)

def cell2291 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 42, 42], ![9, 201, 201, 255, 255], 3272493/10^8, 264217731/10^8⟩
theorem cell2291_ok : cell2291.linearCheck = true ∨ cell2291.check = true :=
  Or.inl (by decide +kernel)

def cell2292 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 42, 43], ![9, 201, 201, 255, 261], 3272493/10^8, 259389115/10^8⟩
theorem cell2292_ok : cell2292.linearCheck = true ∨ cell2292.check = true :=
  Or.inr (by decide +kernel)

def cell2293 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 43, 47], ![9, 201, 201, 261, 285], 3272493/10^8, 233608878/10^8⟩
theorem cell2293_ok : cell2293.linearCheck = true ∨ cell2293.check = true :=
  Or.inr (by decide +kernel)

def cell2294 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 44, 46], ![9, 201, 201, 267, 279], 3272493/10^8, 234404280/10^8⟩
theorem cell2294_ok : cell2294.linearCheck = true ∨ cell2294.check = true :=
  Or.inr (by decide +kernel)

def cell2295 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 44, 47], ![9, 201, 201, 267, 285], 3272493/10^8, 228932327/10^8⟩
theorem cell2295_ok : cell2295.linearCheck = true ∨ cell2295.check = true :=
  Or.inr (by decide +kernel)

def cell2296 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 45, 45], ![9, 201, 201, 273, 273], 3272493/10^8, 234670753/10^8⟩
theorem cell2296_ok : cell2296.linearCheck = true ∨ cell2296.check = true :=
  Or.inr (by decide +kernel)

def cell2297 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 45, 46], ![9, 201, 201, 273, 279], 3272493/10^8, 229453885/10^8⟩
theorem cell2297_ok : cell2297.linearCheck = true ∨ cell2297.check = true :=
  Or.inr (by decide +kernel)

def cell2298 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 45, 47], ![9, 201, 201, 273, 285], 3272493/10^8, 224050530/10^8⟩
theorem cell2298_ok : cell2298.linearCheck = true ∨ cell2298.check = true :=
  Or.inl (by decide +kernel)

def cell2299 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 82, 82], ![9, 201, 201, 495, 495], 3272493/10^8, 210652352/10^8⟩
theorem cell2299_ok : cell2299.linearCheck = true ∨ cell2299.check = true :=
  Or.inl (by decide +kernel)

def cell2300 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 82, 83], ![9, 201, 201, 495, 501], 3272493/10^8, 215953603/10^8⟩
theorem cell2300_ok : cell2300.linearCheck = true ∨ cell2300.check = true :=
  Or.inl (by decide +kernel)

def cell2301 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 82, 84], ![9, 201, 201, 495, 507], 3272493/10^8, 221068278/10^8⟩
theorem cell2301_ok : cell2301.linearCheck = true ∨ cell2301.check = true :=
  Or.inl (by decide +kernel)

def cell2302 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 82, 85], ![9, 201, 201, 495, 513], 3272493/10^8, 225987869/10^8⟩
theorem cell2302_ok : cell2302.linearCheck = true ∨ cell2302.check = true :=
  Or.inl (by decide +kernel)

def cell2303 : QuadraticCell :=
  ⟨96, ![1, 33, 33, 82, 86], ![9, 201, 201, 495, 519], 3272493/10^8, 230704445/10^8⟩
theorem cell2303_ok : cell2303.linearCheck = true ∨ cell2303.check = true :=
  Or.inr (by decide +kernel)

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
end Profiles96_1920_2304
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles96_1920_2304.all_physical
