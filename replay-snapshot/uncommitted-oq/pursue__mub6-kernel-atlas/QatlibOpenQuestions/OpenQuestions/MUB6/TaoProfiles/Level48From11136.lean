module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_11136_11520

def cell11136 : QuadraticCell :=
  ⟨48, ![10, 11, 12, 25, 25], ![126, 138, 150, 306, 306], 6544985/10^8, 269750921/10^8⟩
theorem cell11136_ok : cell11136.linearCheck = true ∨ cell11136.check = true :=
  Or.inr (by decide +kernel)

def cell11137 : QuadraticCell :=
  ⟨48, ![10, 11, 12, 27, 27], ![126, 138, 150, 330, 330], 6544985/10^8, 217590012/10^8⟩
theorem cell11137_ok : cell11137.linearCheck = true ∨ cell11137.check = true :=
  Or.inr (by decide +kernel)

def cell11138 : QuadraticCell :=
  ⟨48, ![10, 11, 13, 24, 24], ![126, 138, 162, 294, 294], 6544985/10^8, 297768279/10^8⟩
theorem cell11138_ok : cell11138.linearCheck = true ∨ cell11138.check = true :=
  Or.inl (by decide +kernel)

def cell11139 : QuadraticCell :=
  ⟨48, ![10, 11, 13, 24, 25], ![126, 138, 162, 294, 306], 6544985/10^8, 284925692/10^8⟩
theorem cell11139_ok : cell11139.linearCheck = true ∨ cell11139.check = true :=
  Or.inl (by decide +kernel)

def cell11140 : QuadraticCell :=
  ⟨48, ![10, 11, 13, 24, 26], ![126, 138, 162, 294, 318], 6544985/10^8, 271873553/10^8⟩
theorem cell11140_ok : cell11140.linearCheck = true ∨ cell11140.check = true :=
  Or.inr (by decide +kernel)

def cell11141 : QuadraticCell :=
  ⟨48, ![10, 11, 13, 25, 25], ![126, 138, 162, 306, 306], 6544985/10^8, 272105783/10^8⟩
theorem cell11141_ok : cell11141.linearCheck = true ∨ cell11141.check = true :=
  Or.inr (by decide +kernel)

def cell11142 : QuadraticCell :=
  ⟨48, ![10, 11, 13, 27, 27], ![126, 138, 162, 330, 330], 6544985/10^8, 219897563/10^8⟩
theorem cell11142_ok : cell11142.linearCheck = true ∨ cell11142.check = true :=
  Or.inr (by decide +kernel)

def cell11143 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 22, 26], ![126, 138, 174, 270, 318], 6544985/10^8, 296868878/10^8⟩
theorem cell11143_ok : cell11143.linearCheck = true ∨ cell11143.check = true :=
  Or.inl (by decide +kernel)

def cell11144 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 22, 27], ![126, 138, 174, 270, 330], 6544985/10^8, 283807600/10^8⟩
theorem cell11144_ok : cell11144.linearCheck = true ∨ cell11144.check = true :=
  Or.inl (by decide +kernel)

def cell11145 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 23, 26], ![126, 138, 174, 282, 318], 6544985/10^8, 285270681/10^8⟩
theorem cell11145_ok : cell11145.linearCheck = true ∨ cell11145.check = true :=
  Or.inl (by decide +kernel)

def cell11146 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 23, 27], ![126, 138, 174, 282, 330], 6544985/10^8, 272197250/10^8⟩
theorem cell11146_ok : cell11146.linearCheck = true ∨ cell11146.check = true :=
  Or.inr (by decide +kernel)

def cell11147 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 24, 24], ![126, 138, 174, 294, 294], 6544985/10^8, 298785326/10^8⟩
theorem cell11147_ok : cell11147.linearCheck = true ∨ cell11147.check = true :=
  Or.inl (by decide +kernel)

def cell11148 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 24, 25], ![126, 138, 174, 294, 306], 6544985/10^8, 286066495/10^8⟩
theorem cell11148_ok : cell11148.linearCheck = true ∨ cell11148.check = true :=
  Or.inl (by decide +kernel)

def cell11149 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 24, 26], ![126, 138, 174, 294, 318], 6544985/10^8, 273068890/10^8⟩
theorem cell11149_ok : cell11149.linearCheck = true ∨ cell11149.check = true :=
  Or.inr (by decide +kernel)

def cell11150 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 25, 25], ![126, 138, 174, 306, 306], 6544985/10^8, 273381809/10^8⟩
theorem cell11150_ok : cell11150.linearCheck = true ∨ cell11150.check = true :=
  Or.inr (by decide +kernel)

def cell11151 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 26, 28], ![126, 138, 174, 318, 342], 6544985/10^8, 221384696/10^8⟩
theorem cell11151_ok : cell11151.linearCheck = true ∨ cell11151.check = true :=
  Or.inr (by decide +kernel)

def cell11152 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 26, 29], ![126, 138, 174, 318, 354], 6544985/10^8, 208791110/10^8⟩
theorem cell11152_ok : cell11152.linearCheck = true ∨ cell11152.check = true :=
  Or.inl (by decide +kernel)

def cell11153 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 27, 27], ![126, 138, 174, 330, 330], 6544985/10^8, 221272821/10^8⟩
theorem cell11153_ok : cell11153.linearCheck = true ∨ cell11153.check = true :=
  Or.inr (by decide +kernel)

def cell11154 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 27, 28], ![126, 138, 174, 330, 342], 6544985/10^8, 208304173/10^8⟩
theorem cell11154_ok : cell11154.linearCheck = true ∨ cell11154.check = true :=
  Or.inl (by decide +kernel)

def cell11155 : QuadraticCell :=
  ⟨48, ![10, 11, 14, 27, 29], ![126, 138, 174, 330, 354], 6544985/10^8, 195713356/10^8⟩
theorem cell11155_ok : cell11155.linearCheck = true ∨ cell11155.check = true :=
  Or.inl (by decide +kernel)

def cell11156 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 22, 26], ![126, 138, 186, 270, 318], 6544985/10^8, 296461422/10^8⟩
theorem cell11156_ok : cell11156.linearCheck = true ∨ cell11156.check = true :=
  Or.inl (by decide +kernel)

def cell11157 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 22, 27], ![126, 138, 186, 270, 330], 6544985/10^8, 283381364/10^8⟩
theorem cell11157_ok : cell11157.linearCheck = true ∨ cell11157.check = true :=
  Or.inl (by decide +kernel)

def cell11158 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 23, 26], ![126, 138, 186, 282, 318], 6544985/10^8, 285146818/10^8⟩
theorem cell11158_ok : cell11158.linearCheck = true ∨ cell11158.check = true :=
  Or.inl (by decide +kernel)

def cell11159 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 23, 27], ![126, 138, 186, 282, 330], 6544985/10^8, 272067436/10^8⟩
theorem cell11159_ok : cell11159.linearCheck = true ∨ cell11159.check = true :=
  Or.inr (by decide +kernel)

def cell11160 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 24, 24], ![126, 138, 186, 294, 294], 6544985/10^8, 298663252/10^8⟩
theorem cell11160_ok : cell11160.linearCheck = true ∨ cell11160.check = true :=
  Or.inl (by decide +kernel)

def cell11161 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 24, 25], ![126, 138, 186, 294, 306], 6544985/10^8, 286093823/10^8⟩
theorem cell11161_ok : cell11161.linearCheck = true ∨ cell11161.check = true :=
  Or.inl (by decide +kernel)

def cell11162 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 24, 26], ![126, 138, 186, 294, 318], 6544985/10^8, 273179285/10^8⟩
theorem cell11162_ok : cell11162.linearCheck = true ∨ cell11162.check = true :=
  Or.inr (by decide +kernel)

def cell11163 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 25, 25], ![126, 138, 186, 306, 306], 6544985/10^8, 273572329/10^8⟩
theorem cell11163_ok : cell11163.linearCheck = true ∨ cell11163.check = true :=
  Or.inr (by decide +kernel)

def cell11164 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 26, 28], ![126, 138, 186, 318, 342], 6544985/10^8, 221720671/10^8⟩
theorem cell11164_ok : cell11164.linearCheck = true ∨ cell11164.check = true :=
  Or.inr (by decide +kernel)

def cell11165 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 26, 29], ![126, 138, 186, 318, 354], 6544985/10^8, 208935470/10^8⟩
theorem cell11165_ok : cell11165.linearCheck = true ∨ cell11165.check = true :=
  Or.inl (by decide +kernel)

def cell11166 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 27, 27], ![126, 138, 186, 330, 330], 6544985/10^8, 221709721/10^8⟩
theorem cell11166_ok : cell11166.linearCheck = true ∨ cell11166.check = true :=
  Or.inr (by decide +kernel)

def cell11167 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 27, 28], ![126, 138, 186, 330, 342], 6544985/10^8, 208661211/10^8⟩
theorem cell11167_ok : cell11167.linearCheck = true ∨ cell11167.check = true :=
  Or.inl (by decide +kernel)

def cell11168 : QuadraticCell :=
  ⟨48, ![10, 11, 15, 27, 29], ![126, 138, 186, 330, 354], 6544985/10^8, 195867355/10^8⟩
theorem cell11168_ok : cell11168.linearCheck = true ∨ cell11168.check = true :=
  Or.inl (by decide +kernel)

def cell11169 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 22, 26], ![126, 138, 198, 270, 318], 6544985/10^8, 294920557/10^8⟩
theorem cell11169_ok : cell11169.linearCheck = true ∨ cell11169.check = true :=
  Or.inl (by decide +kernel)

def cell11170 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 22, 27], ![126, 138, 198, 270, 330], 6544985/10^8, 281848230/10^8⟩
theorem cell11170_ok : cell11170.linearCheck = true ∨ cell11170.check = true :=
  Or.inl (by decide +kernel)

def cell11171 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 22, 28], ![126, 138, 198, 270, 342], 6544985/10^8, 268828750/10^8⟩
theorem cell11171_ok : cell11171.linearCheck = true ∨ cell11171.check = true :=
  Or.inr (by decide +kernel)

def cell11172 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 23, 26], ![126, 138, 198, 282, 318], 6544985/10^8, 283911589/10^8⟩
theorem cell11172_ok : cell11172.linearCheck = true ∨ cell11172.check = true :=
  Or.inl (by decide +kernel)

def cell11173 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 23, 27], ![126, 138, 198, 282, 330], 6544985/10^8, 270855014/10^8⟩
theorem cell11173_ok : cell11173.linearCheck = true ∨ cell11173.check = true :=
  Or.inr (by decide +kernel)

def cell11174 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 24, 24], ![126, 138, 198, 294, 294], 6544985/10^8, 297402753/10^8⟩
theorem cell11174_ok : cell11174.linearCheck = true ∨ cell11174.check = true :=
  Or.inl (by decide +kernel)

def cell11175 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 24, 25], ![126, 138, 198, 294, 306], 6544985/10^8, 285007529/10^8⟩
theorem cell11175_ok : cell11175.linearCheck = true ∨ cell11175.check = true :=
  Or.inl (by decide +kernel)

def cell11176 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 24, 26], ![126, 138, 198, 294, 318], 6544985/10^8, 272204163/10^8⟩
theorem cell11176_ok : cell11176.linearCheck = true ∨ cell11176.check = true :=
  Or.inr (by decide +kernel)

def cell11177 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 25, 25], ![126, 138, 198, 306, 306], 6544985/10^8, 272676349/10^8⟩
theorem cell11177_ok : cell11177.linearCheck = true ∨ cell11177.check = true :=
  Or.inr (by decide +kernel)

def cell11178 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 25, 29], ![126, 138, 198, 306, 354], 6544985/10^8, 220926375/10^8⟩
theorem cell11178_ok : cell11178.linearCheck = true ∨ cell11178.check = true :=
  Or.inr (by decide +kernel)

def cell11179 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 26, 28], ![126, 138, 198, 318, 342], 6544985/10^8, 221116335/10^8⟩
theorem cell11179_ok : cell11179.linearCheck = true ∨ cell11179.check = true :=
  Or.inr (by decide +kernel)

def cell11180 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 26, 29], ![126, 138, 198, 318, 354], 6544985/10^8, 208186795/10^8⟩
theorem cell11180_ok : cell11180.linearCheck = true ∨ cell11180.check = true :=
  Or.inl (by decide +kernel)

def cell11181 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 27, 27], ![126, 138, 198, 330, 330], 6544985/10^8, 221206340/10^8⟩
theorem cell11181_ok : cell11181.linearCheck = true ∨ cell11181.check = true :=
  Or.inr (by decide +kernel)

def cell11182 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 27, 28], ![126, 138, 198, 330, 342], 6544985/10^8, 208126272/10^8⟩
theorem cell11182_ok : cell11182.linearCheck = true ∨ cell11182.check = true :=
  Or.inl (by decide +kernel)

def cell11183 : QuadraticCell :=
  ⟨48, ![10, 11, 16, 27, 29], ![126, 138, 198, 330, 354], 6544985/10^8, 195182987/10^8⟩
theorem cell11183_ok : cell11183.linearCheck = true ∨ cell11183.check = true :=
  Or.inl (by decide +kernel)

def cell11184 : QuadraticCell :=
  ⟨48, ![10, 11, 17, 22, 26], ![126, 138, 210, 270, 318], 6544985/10^8, 292255034/10^8⟩
theorem cell11184_ok : cell11184.linearCheck = true ∨ cell11184.check = true :=
  Or.inl (by decide +kernel)

def cell11185 : QuadraticCell :=
  ⟨48, ![10, 11, 17, 22, 27], ![126, 138, 210, 270, 330], 6544985/10^8, 279216518/10^8⟩
theorem cell11185_ok : cell11185.linearCheck = true ∨ cell11185.check = true :=
  Or.inl (by decide +kernel)

def cell11186 : QuadraticCell :=
  ⟨48, ![10, 11, 17, 23, 26], ![126, 138, 210, 282, 318], 6544985/10^8, 281571724/10^8⟩
theorem cell11186_ok : cell11186.linearCheck = true ∨ cell11186.check = true :=
  Or.inl (by decide +kernel)

def cell11187 : QuadraticCell :=
  ⟨48, ![10, 11, 17, 24, 24], ![126, 138, 210, 294, 294], 6544985/10^8, 295011025/10^8⟩
theorem cell11187_ok : cell11187.linearCheck = true ∨ cell11187.check = true :=
  Or.inl (by decide +kernel)

def cell11188 : QuadraticCell :=
  ⟨48, ![10, 11, 17, 24, 25], ![126, 138, 210, 294, 306], 6544985/10^8, 282813546/10^8⟩
theorem cell11188_ok : cell11188.linearCheck = true ∨ cell11188.check = true :=
  Or.inl (by decide +kernel)

def cell11189 : QuadraticCell :=
  ⟨48, ![10, 11, 17, 25, 29], ![126, 138, 210, 306, 354], 6544985/10^8, 219084387/10^8⟩
theorem cell11189_ok : cell11189.linearCheck = true ∨ cell11189.check = true :=
  Or.inr (by decide +kernel)

def cell11190 : QuadraticCell :=
  ⟨48, ![10, 11, 17, 26, 28], ![126, 138, 210, 318, 342], 6544985/10^8, 219574351/10^8⟩
theorem cell11190_ok : cell11190.linearCheck = true ∨ cell11190.check = true :=
  Or.inr (by decide +kernel)

def cell11191 : QuadraticCell :=
  ⟨48, ![10, 11, 17, 26, 29], ![126, 138, 210, 318, 354], 6544985/10^8, 206548308/10^8⟩
theorem cell11191_ok : cell11191.linearCheck = true ∨ cell11191.check = true :=
  Or.inl (by decide +kernel)

def cell11192 : QuadraticCell :=
  ⟨48, ![10, 11, 17, 27, 27], ![126, 138, 210, 330, 330], 6544985/10^8, 219764896/10^8⟩
theorem cell11192_ok : cell11192.linearCheck = true ∨ cell11192.check = true :=
  Or.inr (by decide +kernel)

def cell11193 : QuadraticCell :=
  ⟨48, ![10, 11, 17, 27, 28], ![126, 138, 210, 330, 342], 6544985/10^8, 206701661/10^8⟩
theorem cell11193_ok : cell11193.linearCheck = true ∨ cell11193.check = true :=
  Or.inl (by decide +kernel)

def cell11194 : QuadraticCell :=
  ⟨48, ![10, 11, 17, 27, 29], ![126, 138, 210, 330, 354], 6544985/10^8, 193663186/10^8⟩
theorem cell11194_ok : cell11194.linearCheck = true ∨ cell11194.check = true :=
  Or.inl (by decide +kernel)

def cell11195 : QuadraticCell :=
  ⟨48, ![10, 11, 18, 24, 24], ![126, 138, 222, 294, 294], 6544985/10^8, 291501807/10^8⟩
theorem cell11195_ok : cell11195.linearCheck = true ∨ cell11195.check = true :=
  Or.inl (by decide +kernel)

def cell11196 : QuadraticCell :=
  ⟨48, ![10, 11, 18, 24, 25], ![126, 138, 222, 294, 306], 6544985/10^8, 279523921/10^8⟩
theorem cell11196_ok : cell11196.linearCheck = true ∨ cell11196.check = true :=
  Or.inl (by decide +kernel)

def cell11197 : QuadraticCell :=
  ⟨48, ![10, 11, 18, 25, 29], ![126, 138, 222, 306, 354], 6544985/10^8, 216313906/10^8⟩
theorem cell11197_ok : cell11197.linearCheck = true ∨ cell11197.check = true :=
  Or.inr (by decide +kernel)

def cell11198 : QuadraticCell :=
  ⟨48, ![10, 11, 18, 26, 28], ![126, 138, 222, 318, 342], 6544985/10^8, 217101517/10^8⟩
theorem cell11198_ok : cell11198.linearCheck = true ∨ cell11198.check = true :=
  Or.inr (by decide +kernel)

def cell11199 : QuadraticCell :=
  ⟨48, ![10, 11, 18, 26, 29], ![126, 138, 222, 318, 354], 6544985/10^8, 204027065/10^8⟩
theorem cell11199_ok : cell11199.linearCheck = true ∨ cell11199.check = true :=
  Or.inl (by decide +kernel)

def cell11200 : QuadraticCell :=
  ⟨48, ![10, 11, 18, 27, 27], ![126, 138, 222, 330, 330], 6544985/10^8, 217391742/10^8⟩
theorem cell11200_ok : cell11200.linearCheck = true ∨ cell11200.check = true :=
  Or.inr (by decide +kernel)

def cell11201 : QuadraticCell :=
  ⟨48, ![10, 11, 18, 27, 28], ![126, 138, 222, 330, 342], 6544985/10^8, 204393508/10^8⟩
theorem cell11201_ok : cell11201.linearCheck = true ∨ cell11201.check = true :=
  Or.inl (by decide +kernel)

def cell11202 : QuadraticCell :=
  ⟨48, ![10, 11, 18, 27, 29], ![126, 138, 222, 330, 354], 6544985/10^8, 191314469/10^8⟩
theorem cell11202_ok : cell11202.linearCheck = true ∨ cell11202.check = true :=
  Or.inl (by decide +kernel)

def cell11203 : QuadraticCell :=
  ⟨48, ![10, 11, 19, 24, 24], ![126, 138, 234, 294, 294], 6544985/10^8, 286895468/10^8⟩
theorem cell11203_ok : cell11203.linearCheck = true ∨ cell11203.check = true :=
  Or.inl (by decide +kernel)

def cell11204 : QuadraticCell :=
  ⟨48, ![10, 11, 19, 24, 25], ![126, 138, 234, 294, 306], 6544985/10^8, 275156871/10^8⟩
theorem cell11204_ok : cell11204.linearCheck = true ∨ cell11204.check = true :=
  Or.inr (by decide +kernel)

def cell11205 : QuadraticCell :=
  ⟨48, ![10, 11, 19, 25, 29], ![126, 138, 234, 306, 354], 6544985/10^8, 212627170/10^8⟩
theorem cell11205_ok : cell11205.linearCheck = true ∨ cell11205.check = true :=
  Or.inr (by decide +kernel)

def cell11206 : QuadraticCell :=
  ⟨48, ![10, 11, 19, 26, 28], ![126, 138, 234, 318, 342], 6544985/10^8, 213708747/10^8⟩
theorem cell11206_ok : cell11206.linearCheck = true ∨ cell11206.check = true :=
  Or.inr (by decide +kernel)

def cell11207 : QuadraticCell :=
  ⟨48, ![10, 11, 19, 26, 29], ![126, 138, 234, 318, 354], 6544985/10^8, 200633927/10^8⟩
theorem cell11207_ok : cell11207.linearCheck = true ∨ cell11207.check = true :=
  Or.inl (by decide +kernel)

def cell11208 : QuadraticCell :=
  ⟨48, ![10, 11, 19, 27, 27], ![126, 138, 234, 330, 330], 6544985/10^8, 214097351/10^8⟩
theorem cell11208_ok : cell11208.linearCheck = true ∨ cell11208.check = true :=
  Or.inr (by decide +kernel)

def cell11209 : QuadraticCell :=
  ⟨48, ![10, 11, 19, 27, 28], ![126, 138, 234, 330, 342], 6544985/10^8, 201211751/10^8⟩
theorem cell11209_ok : cell11209.linearCheck = true ∨ cell11209.check = true :=
  Or.inl (by decide +kernel)

def cell11210 : QuadraticCell :=
  ⟨48, ![10, 11, 19, 27, 29], ![126, 138, 234, 330, 354], 6544985/10^8, 188146905/10^8⟩
theorem cell11210_ok : cell11210.linearCheck = true ∨ cell11210.check = true :=
  Or.inl (by decide +kernel)

def cell11211 : QuadraticCell :=
  ⟨48, ![10, 11, 20, 27, 27], ![126, 138, 246, 330, 330], 6544985/10^8, 209896287/10^8⟩
theorem cell11211_ok : cell11211.linearCheck = true ∨ cell11211.check = true :=
  Or.inl (by decide +kernel)

def cell11212 : QuadraticCell :=
  ⟨48, ![10, 11, 21, 26, 27], ![126, 138, 258, 318, 330], 6544985/10^8, 216841448/10^8⟩
theorem cell11212_ok : cell11212.linearCheck = true ∨ cell11212.check = true :=
  Or.inr (by decide +kernel)

def cell11213 : QuadraticCell :=
  ⟨48, ![10, 11, 21, 27, 27], ![126, 138, 258, 330, 330], 6544985/10^8, 204807161/10^8⟩
theorem cell11213_ok : cell11213.linearCheck = true ∨ cell11213.check = true :=
  Or.inl (by decide +kernel)

def cell11214 : QuadraticCell :=
  ⟨48, ![10, 12, 16, 26, 29], ![126, 150, 198, 318, 354], 6544985/10^8, 214739078/10^8⟩
theorem cell11214_ok : cell11214.linearCheck = true ∨ cell11214.check = true :=
  Or.inr (by decide +kernel)

def cell11215 : QuadraticCell :=
  ⟨48, ![10, 12, 16, 27, 28], ![126, 150, 198, 330, 342], 6544985/10^8, 214860514/10^8⟩
theorem cell11215_ok : cell11215.linearCheck = true ∨ cell11215.check = true :=
  Or.inr (by decide +kernel)

def cell11216 : QuadraticCell :=
  ⟨48, ![10, 12, 16, 27, 29], ![126, 150, 198, 330, 354], 6544985/10^8, 201833031/10^8⟩
theorem cell11216_ok : cell11216.linearCheck = true ∨ cell11216.check = true :=
  Or.inl (by decide +kernel)

def cell11217 : QuadraticCell :=
  ⟨48, ![10, 12, 16, 28, 28], ![126, 150, 198, 342, 342], 6544985/10^8, 201793072/10^8⟩
theorem cell11217_ok : cell11217.linearCheck = true ∨ cell11217.check = true :=
  Or.inl (by decide +kernel)

def cell11218 : QuadraticCell :=
  ⟨48, ![10, 12, 16, 28, 29], ![126, 150, 198, 342, 354], 6544985/10^8, 188762426/10^8⟩
theorem cell11218_ok : cell11218.linearCheck = true ∨ cell11218.check = true :=
  Or.inl (by decide +kernel)

def cell11219 : QuadraticCell :=
  ⟨48, ![10, 12, 16, 29, 29], ![126, 150, 198, 354, 354], 6544985/10^8, 175739206/10^8⟩
theorem cell11219_ok : cell11219.linearCheck = true ∨ cell11219.check = true :=
  Or.inl (by decide +kernel)

def cell11220 : QuadraticCell :=
  ⟨48, ![10, 12, 17, 26, 29], ![126, 150, 210, 318, 354], 6544985/10^8, 213786865/10^8⟩
theorem cell11220_ok : cell11220.linearCheck = true ∨ cell11220.check = true :=
  Or.inr (by decide +kernel)

def cell11221 : QuadraticCell :=
  ⟨48, ![10, 12, 17, 27, 28], ![126, 150, 210, 330, 342], 6544985/10^8, 214115768/10^8⟩
theorem cell11221_ok : cell11221.linearCheck = true ∨ cell11221.check = true :=
  Or.inr (by decide +kernel)

def cell11222 : QuadraticCell :=
  ⟨48, ![10, 12, 17, 27, 29], ![126, 150, 210, 330, 354], 6544985/10^8, 201040030/10^8⟩
theorem cell11222_ok : cell11222.linearCheck = true ∨ cell11222.check = true :=
  Or.inl (by decide +kernel)

def cell11223 : QuadraticCell :=
  ⟨48, ![10, 12, 17, 28, 28], ![126, 150, 210, 342, 342], 6544985/10^8, 201110994/10^8⟩
theorem cell11223_ok : cell11223.linearCheck = true ∨ cell11223.check = true :=
  Or.inl (by decide +kernel)

def cell11224 : QuadraticCell :=
  ⟨48, ![10, 12, 17, 28, 29], ![126, 150, 210, 342, 354], 6544985/10^8, 188033086/10^8⟩
theorem cell11224_ok : cell11224.linearCheck = true ∨ cell11224.check = true :=
  Or.inl (by decide +kernel)

def cell11225 : QuadraticCell :=
  ⟨48, ![10, 12, 17, 29, 29], ![126, 150, 210, 354, 354], 6544985/10^8, 174955584/10^8⟩
theorem cell11225_ok : cell11225.linearCheck = true ∨ cell11225.check = true :=
  Or.inl (by decide +kernel)

def cell11226 : QuadraticCell :=
  ⟨48, ![10, 12, 18, 26, 29], ![126, 150, 222, 318, 354], 6544985/10^8, 211923664/10^8⟩
theorem cell11226_ok : cell11226.linearCheck = true ∨ cell11226.check = true :=
  Or.inl (by decide +kernel)

def cell11227 : QuadraticCell :=
  ⟨48, ![10, 12, 18, 26, 30], ![126, 150, 222, 318, 366], 6544985/10^8, 198931055/10^8⟩
theorem cell11227_ok : cell11227.linearCheck = true ∨ cell11227.check = true :=
  Or.inl (by decide +kernel)

def cell11228 : QuadraticCell :=
  ⟨48, ![10, 12, 18, 26, 31], ![126, 150, 222, 318, 378], 6544985/10^8, 186287674/10^8⟩
theorem cell11228_ok : cell11228.linearCheck = true ∨ cell11228.check = true :=
  Or.inl (by decide +kernel)

def cell11229 : QuadraticCell :=
  ⟨48, ![10, 12, 18, 27, 28], ![126, 150, 222, 330, 342], 6544985/10^8, 212458624/10^8⟩
theorem cell11229_ok : cell11229.linearCheck = true ∨ cell11229.check = true :=
  Or.inr (by decide +kernel)

def cell11230 : QuadraticCell :=
  ⟨48, ![10, 12, 18, 27, 29], ![126, 150, 222, 330, 354], 6544985/10^8, 199386222/10^8⟩
theorem cell11230_ok : cell11230.linearCheck = true ∨ cell11230.check = true :=
  Or.inl (by decide +kernel)

def cell11231 : QuadraticCell :=
  ⟨48, ![10, 12, 18, 27, 30], ![126, 150, 222, 330, 366], 6544985/10^8, 186367775/10^8⟩
theorem cell11231_ok : cell11231.linearCheck = true ∨ cell11231.check = true :=
  Or.inl (by decide +kernel)

def cell11232 : QuadraticCell :=
  ⟨48, ![10, 12, 18, 27, 31], ![126, 150, 222, 330, 378], 6544985/10^8, 173663004/10^8⟩
theorem cell11232_ok : cell11232.linearCheck = true ∨ cell11232.check = true :=
  Or.inl (by decide +kernel)

def cell11233 : QuadraticCell :=
  ⟨48, ![10, 12, 18, 28, 28], ![126, 150, 222, 342, 342], 6544985/10^8, 199567799/10^8⟩
theorem cell11233_ok : cell11233.linearCheck = true ∨ cell11233.check = true :=
  Or.inl (by decide +kernel)

def cell11234 : QuadraticCell :=
  ⟨48, ![10, 12, 18, 28, 29], ![126, 150, 222, 342, 354], 6544985/10^8, 186501428/10^8⟩
theorem cell11234_ok : cell11234.linearCheck = true ∨ cell11234.check = true :=
  Or.inl (by decide +kernel)

def cell11235 : QuadraticCell :=
  ⟨48, ![10, 12, 18, 29, 29], ![126, 150, 222, 354, 354], 6544985/10^8, 173437207/10^8⟩
theorem cell11235_ok : cell11235.linearCheck = true ∨ cell11235.check = true :=
  Or.inl (by decide +kernel)

def cell11236 : QuadraticCell :=
  ⟨48, ![10, 12, 19, 26, 29], ![126, 150, 234, 318, 354], 6544985/10^8, 209157573/10^8⟩
theorem cell11236_ok : cell11236.linearCheck = true ∨ cell11236.check = true :=
  Or.inl (by decide +kernel)

def cell11237 : QuadraticCell :=
  ⟨48, ![10, 12, 19, 26, 30], ![126, 150, 234, 318, 366], 6544985/10^8, 196095595/10^8⟩
theorem cell11237_ok : cell11237.linearCheck = true ∨ cell11237.check = true :=
  Or.inl (by decide +kernel)

def cell11238 : QuadraticCell :=
  ⟨48, ![10, 12, 19, 26, 31], ![126, 150, 234, 318, 378], 6544985/10^8, 183256692/10^8⟩
theorem cell11238_ok : cell11238.linearCheck = true ∨ cell11238.check = true :=
  Or.inl (by decide +kernel)

def cell11239 : QuadraticCell :=
  ⟨48, ![10, 12, 19, 27, 28], ![126, 150, 234, 330, 342], 6544985/10^8, 209896287/10^8⟩
theorem cell11239_ok : cell11239.linearCheck = true ∨ cell11239.check = true :=
  Or.inl (by decide +kernel)

def cell11240 : QuadraticCell :=
  ⟨48, ![10, 12, 19, 27, 29], ![126, 150, 234, 330, 354], 6544985/10^8, 196878691/10^8⟩
theorem cell11240_ok : cell11240.linearCheck = true ∨ cell11240.check = true :=
  Or.inl (by decide +kernel)

def cell11241 : QuadraticCell :=
  ⟨48, ![10, 12, 19, 27, 30], ![126, 150, 234, 330, 366], 6544985/10^8, 183804156/10^8⟩
theorem cell11241_ok : cell11241.linearCheck = true ∨ cell11241.check = true :=
  Or.inl (by decide +kernel)

def cell11242 : QuadraticCell :=
  ⟨48, ![10, 12, 19, 27, 31], ![126, 150, 234, 330, 378], 6544985/10^8, 170908921/10^8⟩
theorem cell11242_ok : cell11242.linearCheck = true ∨ cell11242.check = true :=
  Or.inl (by decide +kernel)

def cell11243 : QuadraticCell :=
  ⟨48, ![10, 12, 19, 28, 28], ![126, 150, 234, 342, 342], 6544985/10^8, 197170097/10^8⟩
theorem cell11243_ok : cell11243.linearCheck = true ∨ cell11243.check = true :=
  Or.inl (by decide +kernel)

def cell11244 : QuadraticCell :=
  ⟨48, ![10, 12, 19, 28, 29], ![126, 150, 234, 342, 354], 6544985/10^8, 184174083/10^8⟩
theorem cell11244_ok : cell11244.linearCheck = true ∨ cell11244.check = true :=
  Or.inl (by decide +kernel)

def cell11245 : QuadraticCell :=
  ⟨48, ![10, 12, 19, 29, 29], ![126, 150, 234, 354, 354], 6544985/10^8, 171190958/10^8⟩
theorem cell11245_ok : cell11245.linearCheck = true ∨ cell11245.check = true :=
  Or.inl (by decide +kernel)

def cell11246 : QuadraticCell :=
  ⟨48, ![10, 12, 20, 26, 28], ![126, 150, 246, 318, 342], 6544985/10^8, 218461272/10^8⟩
theorem cell11246_ok : cell11246.linearCheck = true ∨ cell11246.check = true :=
  Or.inr (by decide +kernel)

def cell11247 : QuadraticCell :=
  ⟨48, ![10, 12, 20, 26, 29], ![126, 150, 246, 318, 354], 6544985/10^8, 205500624/10^8⟩
theorem cell11247_ok : cell11247.linearCheck = true ∨ cell11247.check = true :=
  Or.inl (by decide +kernel)

def cell11248 : QuadraticCell :=
  ⟨48, ![10, 12, 20, 27, 28], ![126, 150, 246, 330, 342], 6544985/10^8, 206439900/10^8⟩
theorem cell11248_ok : cell11248.linearCheck = true ∨ cell11248.check = true :=
  Or.inl (by decide +kernel)

def cell11249 : QuadraticCell :=
  ⟨48, ![10, 12, 20, 27, 29], ![126, 150, 246, 330, 354], 6544985/10^8, 193528180/10^8⟩
theorem cell11249_ok : cell11249.linearCheck = true ∨ cell11249.check = true :=
  Or.inl (by decide +kernel)

def cell11250 : QuadraticCell :=
  ⟨48, ![10, 12, 20, 28, 28], ![126, 150, 246, 342, 342], 6544985/10^8, 193928159/10^8⟩
theorem cell11250_ok : cell11250.linearCheck = true ∨ cell11250.check = true :=
  Or.inl (by decide +kernel)

def cell11251 : QuadraticCell :=
  ⟨48, ![10, 12, 20, 28, 29], ![126, 150, 246, 342, 354], 6544985/10^8, 181061131/10^8⟩
theorem cell11251_ok : cell11251.linearCheck = true ∨ cell11251.check = true :=
  Or.inl (by decide +kernel)

def cell11252 : QuadraticCell :=
  ⟨48, ![10, 12, 20, 29, 29], ![126, 150, 246, 354, 354], 6544985/10^8, 168227051/10^8⟩
theorem cell11252_ok : cell11252.linearCheck = true ∨ cell11252.check = true :=
  Or.inl (by decide +kernel)

def cell11253 : QuadraticCell :=
  ⟨48, ![10, 12, 21, 26, 28], ![126, 150, 258, 318, 342], 6544985/10^8, 213804002/10^8⟩
theorem cell11253_ok : cell11253.linearCheck = true ∨ cell11253.check = true :=
  Or.inr (by decide +kernel)

def cell11254 : QuadraticCell :=
  ⟨48, ![10, 12, 21, 26, 29], ![126, 150, 258, 318, 354], 6544985/10^8, 200968736/10^8⟩
theorem cell11254_ok : cell11254.linearCheck = true ∨ cell11254.check = true :=
  Or.inl (by decide +kernel)

def cell11255 : QuadraticCell :=
  ⟨48, ![10, 12, 21, 27, 28], ![126, 150, 258, 330, 342], 6544985/10^8, 202104508/10^8⟩
theorem cell11255_ok : cell11255.linearCheck = true ∨ cell11255.check = true :=
  Or.inl (by decide +kernel)

def cell11256 : QuadraticCell :=
  ⟨48, ![10, 12, 21, 27, 29], ![126, 150, 258, 330, 354], 6544985/10^8, 189349040/10^8⟩
theorem cell11256_ok : cell11256.linearCheck = true ∨ cell11256.check = true :=
  Or.inl (by decide +kernel)

def cell11257 : QuadraticCell :=
  ⟨48, ![10, 12, 21, 28, 28], ![126, 150, 258, 342, 342], 6544985/10^8, 189855872/10^8⟩
theorem cell11257_ok : cell11257.linearCheck = true ∨ cell11257.check = true :=
  Or.inl (by decide +kernel)

def cell11258 : QuadraticCell :=
  ⟨48, ![10, 12, 21, 28, 29], ![126, 150, 258, 342, 354], 6544985/10^8, 177176062/10^8⟩
theorem cell11258_ok : cell11258.linearCheck = true ∨ cell11258.check = true :=
  Or.inl (by decide +kernel)

def cell11259 : QuadraticCell :=
  ⟨48, ![10, 12, 21, 29, 29], ![126, 150, 258, 354, 354], 6544985/10^8, 164559009/10^8⟩
theorem cell11259_ok : cell11259.linearCheck = true ∨ cell11259.check = true :=
  Or.inl (by decide +kernel)

def cell11260 : QuadraticCell :=
  ⟨48, ![10, 13, 16, 26, 29], ![126, 162, 198, 318, 354], 6544985/10^8, 220400477/10^8⟩
theorem cell11260_ok : cell11260.linearCheck = true ∨ cell11260.check = true :=
  Or.inr (by decide +kernel)

def cell11261 : QuadraticCell :=
  ⟨48, ![10, 13, 16, 27, 28], ![126, 162, 198, 330, 342], 6544985/10^8, 220705851/10^8⟩
theorem cell11261_ok : cell11261.linearCheck = true ∨ cell11261.check = true :=
  Or.inr (by decide +kernel)

def cell11262 : QuadraticCell :=
  ⟨48, ![10, 13, 16, 27, 29], ![126, 162, 198, 330, 354], 6544985/10^8, 207633093/10^8⟩
theorem cell11262_ok : cell11262.linearCheck = true ∨ cell11262.check = true :=
  Or.inl (by decide +kernel)

def cell11263 : QuadraticCell :=
  ⟨48, ![10, 13, 16, 28, 28], ![126, 162, 198, 342, 342], 6544985/10^8, 207690923/10^8⟩
theorem cell11263_ok : cell11263.linearCheck = true ∨ cell11263.check = true :=
  Or.inl (by decide +kernel)

def cell11264 : QuadraticCell :=
  ⟨48, ![10, 13, 16, 28, 29], ![126, 162, 198, 342, 354], 6544985/10^8, 194615586/10^8⟩
theorem cell11264_ok : cell11264.linearCheck = true ∨ cell11264.check = true :=
  Or.inl (by decide +kernel)

def cell11265 : QuadraticCell :=
  ⟨48, ![10, 13, 16, 29, 29], ![126, 162, 198, 354, 354], 6544985/10^8, 181541011/10^8⟩
theorem cell11265_ok : cell11265.linearCheck = true ∨ cell11265.check = true :=
  Or.inl (by decide +kernel)

def cell11266 : QuadraticCell :=
  ⟨48, ![10, 13, 17, 26, 29], ![126, 162, 210, 318, 354], 6544985/10^8, 220146953/10^8⟩
theorem cell11266_ok : cell11266.linearCheck = true ∨ cell11266.check = true :=
  Or.inr (by decide +kernel)

def cell11267 : QuadraticCell :=
  ⟨48, ![10, 13, 17, 27, 28], ![126, 162, 210, 330, 342], 6544985/10^8, 220653467/10^8⟩
theorem cell11267_ok : cell11267.linearCheck = true ∨ cell11267.check = true :=
  Or.inr (by decide +kernel)

def cell11268 : QuadraticCell :=
  ⟨48, ![10, 13, 17, 27, 29], ![126, 162, 210, 330, 354], 6544985/10^8, 207577411/10^8⟩
theorem cell11268_ok : cell11268.linearCheck = true ∨ cell11268.check = true :=
  Or.inl (by decide +kernel)

def cell11269 : QuadraticCell :=
  ⟨48, ![10, 13, 17, 28, 28], ![126, 162, 210, 342, 342], 6544985/10^8, 207742788/10^8⟩
theorem cell11269_ok : cell11269.linearCheck = true ∨ cell11269.check = true :=
  Or.inl (by decide +kernel)

def cell11270 : QuadraticCell :=
  ⟨48, ![10, 13, 17, 28, 29], ![126, 162, 210, 342, 354], 6544985/10^8, 194670935/10^8⟩
theorem cell11270_ok : cell11270.linearCheck = true ∨ cell11270.check = true :=
  Or.inl (by decide +kernel)

def cell11271 : QuadraticCell :=
  ⟨48, ![10, 13, 17, 29, 29], ![126, 162, 210, 354, 354], 6544985/10^8, 181600345/10^8⟩
theorem cell11271_ok : cell11271.linearCheck = true ∨ cell11271.check = true :=
  Or.inl (by decide +kernel)

def cell11272 : QuadraticCell :=
  ⟨48, ![10, 13, 18, 26, 29], ![126, 162, 222, 318, 354], 6544985/10^8, 218958870/10^8⟩
theorem cell11272_ok : cell11272.linearCheck = true ∨ cell11272.check = true :=
  Or.inr (by decide +kernel)

def cell11273 : QuadraticCell :=
  ⟨48, ![10, 13, 18, 26, 30], ![126, 162, 222, 318, 366], 6544985/10^8, 205904323/10^8⟩
theorem cell11273_ok : cell11273.linearCheck = true ∨ cell11273.check = true :=
  Or.inl (by decide +kernel)

def cell11274 : QuadraticCell :=
  ⟨48, ![10, 13, 18, 26, 31], ![126, 162, 222, 318, 378], 6544985/10^8, 193091033/10^8⟩
theorem cell11274_ok : cell11274.linearCheck = true ∨ cell11274.check = true :=
  Or.inl (by decide +kernel)

def cell11275 : QuadraticCell :=
  ⟨48, ![10, 13, 18, 27, 28], ![126, 162, 222, 330, 342], 6544985/10^8, 219664625/10^8⟩
theorem cell11275_ok : cell11275.linearCheck = true ∨ cell11275.check = true :=
  Or.inr (by decide +kernel)

def cell11276 : QuadraticCell :=
  ⟨48, ![10, 13, 18, 27, 29], ![126, 162, 222, 330, 354], 6544985/10^8, 206634081/10^8⟩
theorem cell11276_ok : cell11276.linearCheck = true ∨ cell11276.check = true :=
  Or.inl (by decide +kernel)

def cell11277 : QuadraticCell :=
  ⟨48, ![10, 13, 18, 27, 30], ![126, 162, 222, 330, 366], 6544985/10^8, 193564986/10^8⟩
theorem cell11277_ok : cell11277.linearCheck = true ∨ cell11277.check = true :=
  Or.inl (by decide +kernel)

def cell11278 : QuadraticCell :=
  ⟨48, ![10, 13, 18, 27, 31], ![126, 162, 222, 330, 378], 6544985/10^8, 180696760/10^8⟩
theorem cell11278_ok : cell11278.linearCheck = true ∨ cell11278.check = true :=
  Or.inl (by decide +kernel)

def cell11279 : QuadraticCell :=
  ⟨48, ![10, 13, 18, 28, 28], ![126, 162, 222, 342, 342], 6544985/10^8, 206906333/10^8⟩
theorem cell11279_ok : cell11279.linearCheck = true ∨ cell11279.check = true :=
  Or.inl (by decide +kernel)

def cell11280 : QuadraticCell :=
  ⟨48, ![10, 13, 18, 28, 29], ![126, 162, 222, 342, 354], 6544985/10^8, 193893280/10^8⟩
theorem cell11280_ok : cell11280.linearCheck = true ∨ cell11280.check = true :=
  Or.inl (by decide +kernel)

def cell11281 : QuadraticCell :=
  ⟨48, ![10, 13, 18, 29, 29], ![126, 162, 222, 354, 354], 6544985/10^8, 180889976/10^8⟩
theorem cell11281_ok : cell11281.linearCheck = true ∨ cell11281.check = true :=
  Or.inl (by decide +kernel)

def cell11282 : QuadraticCell :=
  ⟨48, ![10, 13, 19, 26, 29], ![126, 162, 234, 318, 354], 6544985/10^8, 216841447/10^8⟩
theorem cell11282_ok : cell11282.linearCheck = true ∨ cell11282.check = true :=
  Or.inr (by decide +kernel)

def cell11283 : QuadraticCell :=
  ⟨48, ![10, 13, 19, 26, 30], ![126, 162, 234, 318, 366], 6544985/10^8, 203760849/10^8⟩
theorem cell11283_ok : cell11283.linearCheck = true ∨ cell11283.check = true :=
  Or.inl (by decide +kernel)

def cell11284 : QuadraticCell :=
  ⟨48, ![10, 13, 19, 26, 31], ![126, 162, 234, 318, 378], 6544985/10^8, 190803670/10^8⟩
theorem cell11284_ok : cell11284.linearCheck = true ∨ cell11284.check = true :=
  Or.inl (by decide +kernel)

def cell11285 : QuadraticCell :=
  ⟨48, ![10, 13, 19, 27, 28], ![126, 162, 234, 330, 342], 6544985/10^8, 217743674/10^8⟩
theorem cell11285_ok : cell11285.linearCheck = true ∨ cell11285.check = true :=
  Or.inr (by decide +kernel)

def cell11286 : QuadraticCell :=
  ⟨48, ![10, 13, 19, 27, 29], ![126, 162, 234, 330, 354], 6544985/10^8, 204807160/10^8⟩
theorem cell11286_ok : cell11286.linearCheck = true ∨ cell11286.check = true :=
  Or.inl (by decide +kernel)

def cell11287 : QuadraticCell :=
  ⟨48, ![10, 13, 19, 27, 30], ![126, 162, 234, 330, 366], 6544985/10^8, 191730018/10^8⟩
theorem cell11287_ok : cell11287.linearCheck = true ∨ cell11287.check = true :=
  Or.inl (by decide +kernel)

def cell11288 : QuadraticCell :=
  ⟨48, ![10, 13, 19, 27, 31], ![126, 162, 234, 330, 378], 6544985/10^8, 178729727/10^8⟩
theorem cell11288_ok : cell11288.linearCheck = true ∨ cell11288.check = true :=
  Or.inl (by decide +kernel)

def cell11289 : QuadraticCell :=
  ⟨48, ![10, 13, 19, 28, 28], ![126, 162, 234, 342, 342], 6544985/10^8, 205185153/10^8⟩
theorem cell11289_ok : cell11289.linearCheck = true ∨ cell11289.check = true :=
  Or.inl (by decide +kernel)

def cell11290 : QuadraticCell :=
  ⟨48, ![10, 13, 19, 28, 29], ![126, 162, 234, 342, 354], 6544985/10^8, 192285959/10^8⟩
theorem cell11290_ok : cell11290.linearCheck = true ∨ cell11290.check = true :=
  Or.inl (by decide +kernel)

def cell11291 : QuadraticCell :=
  ⟨48, ![10, 13, 19, 29, 29], ![126, 162, 234, 354, 354], 6544985/10^8, 179413039/10^8⟩
theorem cell11291_ok : cell11291.linearCheck = true ∨ cell11291.check = true :=
  Or.inl (by decide +kernel)

def cell11292 : QuadraticCell :=
  ⟨48, ![10, 13, 20, 26, 29], ![126, 162, 246, 318, 354], 6544985/10^8, 213804001/10^8⟩
theorem cell11292_ok : cell11292.linearCheck = true ∨ cell11292.check = true :=
  Or.inr (by decide +kernel)

def cell11293 : QuadraticCell :=
  ⟨48, ![10, 13, 20, 27, 28], ![126, 162, 246, 330, 342], 6544985/10^8, 214899070/10^8⟩
theorem cell11293_ok : cell11293.linearCheck = true ∨ cell11293.check = true :=
  Or.inr (by decide +kernel)

def cell11294 : QuadraticCell :=
  ⟨48, ![10, 13, 20, 27, 29], ![126, 162, 246, 330, 354], 6544985/10^8, 202104507/10^8⟩
theorem cell11294_ok : cell11294.linearCheck = true ∨ cell11294.check = true :=
  Or.inl (by decide +kernel)

def cell11295 : QuadraticCell :=
  ⟨48, ![10, 13, 20, 28, 28], ![126, 162, 246, 342, 342], 6544985/10^8, 202586654/10^8⟩
theorem cell11295_ok : cell11295.linearCheck = true ∨ cell11295.check = true :=
  Or.inl (by decide +kernel)

def cell11296 : QuadraticCell :=
  ⟨48, ![10, 13, 20, 28, 29], ![126, 162, 246, 342, 354], 6544985/10^8, 189855871/10^8⟩
theorem cell11296_ok : cell11296.linearCheck = true ∨ cell11296.check = true :=
  Or.inl (by decide +kernel)

def cell11297 : QuadraticCell :=
  ⟨48, ![10, 13, 20, 29, 29], ![126, 162, 246, 354, 354], 6544985/10^8, 177176061/10^8⟩
theorem cell11297_ok : cell11297.linearCheck = true ∨ cell11297.check = true :=
  Or.inl (by decide +kernel)

def cell11298 : QuadraticCell :=
  ⟨48, ![10, 13, 21, 26, 29], ![126, 162, 258, 318, 354], 6544985/10^8, 209859906/10^8⟩
theorem cell11298_ok : cell11298.linearCheck = true ∨ cell11298.check = true :=
  Or.inl (by decide +kernel)

def cell11299 : QuadraticCell :=
  ⟨48, ![10, 13, 21, 27, 28], ![126, 162, 258, 330, 342], 6544985/10^8, 211143347/10^8⟩
theorem cell11299_ok : cell11299.linearCheck = true ∨ cell11299.check = true :=
  Or.inl (by decide +kernel)

def cell11300 : QuadraticCell :=
  ⟨48, ![10, 13, 21, 27, 29], ![126, 162, 258, 330, 354], 6544985/10^8, 198537747/10^8⟩
theorem cell11300_ok : cell11300.linearCheck = true ∨ cell11300.check = true :=
  Or.inl (by decide +kernel)

def cell11301 : QuadraticCell :=
  ⟨48, ![10, 13, 21, 28, 28], ![126, 162, 258, 342, 342], 6544985/10^8, 199122014/10^8⟩
theorem cell11301_ok : cell11301.linearCheck = true ∨ cell11301.check = true :=
  Or.inl (by decide +kernel)

def cell11302 : QuadraticCell :=
  ⟨48, ![10, 13, 21, 28, 29], ![126, 162, 258, 342, 354], 6544985/10^8, 186613447/10^8⟩
theorem cell11302_ok : cell11302.linearCheck = true ∨ cell11302.check = true :=
  Or.inl (by decide +kernel)

def cell11303 : QuadraticCell :=
  ⟨48, ![10, 13, 21, 29, 29], ![126, 162, 258, 354, 354], 6544985/10^8, 174188938/10^8⟩
theorem cell11303_ok : cell11303.linearCheck = true ∨ cell11303.check = true :=
  Or.inl (by decide +kernel)

def cell11304 : QuadraticCell :=
  ⟨48, ![10, 14, 18, 27, 29], ![126, 174, 222, 330, 354], 6544985/10^8, 213023961/10^8⟩
theorem cell11304_ok : cell11304.linearCheck = true ∨ cell11304.check = true :=
  Or.inr (by decide +kernel)

def cell11305 : QuadraticCell :=
  ⟨48, ![10, 14, 18, 28, 28], ![126, 174, 222, 342, 342], 6544985/10^8, 213387399/10^8⟩
theorem cell11305_ok : cell11305.linearCheck = true ∨ cell11305.check = true :=
  Or.inr (by decide +kernel)

def cell11306 : QuadraticCell :=
  ⟨48, ![10, 14, 18, 28, 29], ![126, 174, 222, 342, 354], 6544985/10^8, 200468450/10^8⟩
theorem cell11306_ok : cell11306.linearCheck = true ∨ cell11306.check = true :=
  Or.inl (by decide +kernel)

def cell11307 : QuadraticCell :=
  ⟨48, ![10, 14, 18, 29, 29], ![126, 174, 222, 354, 354], 6544985/10^8, 187571912/10^8⟩
theorem cell11307_ok : cell11307.linearCheck = true ∨ cell11307.check = true :=
  Or.inl (by decide +kernel)

def cell11308 : QuadraticCell :=
  ⟨48, ![10, 14, 19, 27, 29], ![126, 174, 234, 330, 354], 6544985/10^8, 211893905/10^8⟩
theorem cell11308_ok : cell11308.linearCheck = true ∨ cell11308.check = true :=
  Or.inl (by decide +kernel)

def cell11309 : QuadraticCell :=
  ⟨48, ![10, 14, 19, 28, 28], ![126, 174, 234, 342, 342], 6544985/10^8, 212359103/10^8⟩
theorem cell11309_ok : cell11309.linearCheck = true ∨ cell11309.check = true :=
  Or.inr (by decide +kernel)

def cell11310 : QuadraticCell :=
  ⟨48, ![10, 14, 19, 28, 29], ![126, 174, 234, 342, 354], 6544985/10^8, 199595529/10^8⟩
theorem cell11310_ok : cell11310.linearCheck = true ∨ cell11310.check = true :=
  Or.inl (by decide +kernel)

def cell11311 : QuadraticCell :=
  ⟨48, ![10, 14, 19, 29, 29], ![126, 174, 234, 354, 354], 6544985/10^8, 186875807/10^8⟩
theorem cell11311_ok : cell11311.linearCheck = true ∨ cell11311.check = true :=
  Or.inl (by decide +kernel)

def cell11312 : QuadraticCell :=
  ⟨48, ![10, 14, 20, 28, 28], ![126, 174, 246, 342, 342], 6544985/10^8, 210425212/10^8⟩
theorem cell11312_ok : cell11312.linearCheck = true ∨ cell11312.check = true :=
  Or.inl (by decide +kernel)

def cell11313 : QuadraticCell :=
  ⟨48, ![10, 14, 20, 28, 29], ![126, 174, 246, 342, 354], 6544985/10^8, 197867917/10^8⟩
theorem cell11313_ok : cell11313.linearCheck = true ∨ cell11313.check = true :=
  Or.inl (by decide +kernel)

def cell11314 : QuadraticCell :=
  ⟨48, ![10, 14, 20, 29, 29], ![126, 174, 246, 354, 354], 6544985/10^8, 185383012/10^8⟩
theorem cell11314_ok : cell11314.linearCheck = true ∨ cell11314.check = true :=
  Or.inl (by decide +kernel)

def cell11315 : QuadraticCell :=
  ⟨48, ![10, 14, 21, 28, 28], ![126, 174, 258, 342, 342], 6544985/10^8, 207594112/10^8⟩
theorem cell11315_ok : cell11315.linearCheck = true ∨ cell11315.check = true :=
  Or.inl (by decide +kernel)

def cell11316 : QuadraticCell :=
  ⟨48, ![10, 14, 21, 28, 29], ![126, 174, 258, 342, 354], 6544985/10^8, 195293013/10^8⟩
theorem cell11316_ok : cell11316.linearCheck = true ∨ cell11316.check = true :=
  Or.inl (by decide +kernel)

def cell11317 : QuadraticCell :=
  ⟨48, ![10, 14, 21, 29, 29], ![126, 174, 258, 354, 354], 6544985/10^8, 183100006/10^8⟩
theorem cell11317_ok : cell11317.linearCheck = true ∨ cell11317.check = true :=
  Or.inl (by decide +kernel)

def cell11318 : QuadraticCell :=
  ⟨48, ![10, 15, 18, 27, 29], ![126, 186, 222, 330, 354], 6544985/10^8, 218526145/10^8⟩
theorem cell11318_ok : cell11318.linearCheck = true ∨ cell11318.check = true :=
  Or.inr (by decide +kernel)

def cell11319 : QuadraticCell :=
  ⟨48, ![10, 15, 18, 28, 28], ![126, 186, 222, 342, 342], 6544985/10^8, 218980713/10^8⟩
theorem cell11319_ok : cell11319.linearCheck = true ∨ cell11319.check = true :=
  Or.inr (by decide +kernel)

def cell11320 : QuadraticCell :=
  ⟨48, ![10, 15, 18, 28, 29], ![126, 186, 222, 342, 354], 6544985/10^8, 206197480/10^8⟩
theorem cell11320_ok : cell11320.linearCheck = true ∨ cell11320.check = true :=
  Or.inl (by decide +kernel)

def cell11321 : QuadraticCell :=
  ⟨48, ![10, 15, 18, 29, 29], ![126, 186, 222, 354, 354], 6544985/10^8, 193454011/10^8⟩
theorem cell11321_ok : cell11321.linearCheck = true ∨ cell11321.check = true :=
  Or.inl (by decide +kernel)

def cell11322 : QuadraticCell :=
  ⟨48, ![10, 15, 19, 27, 29], ![126, 186, 234, 330, 354], 6544985/10^8, 218105144/10^8⟩
theorem cell11322_ok : cell11322.linearCheck = true ∨ cell11322.check = true :=
  Or.inr (by decide +kernel)

def cell11323 : QuadraticCell :=
  ⟨48, ![10, 15, 19, 28, 28], ![126, 186, 234, 342, 342], 6544985/10^8, 218657536/10^8⟩
theorem cell11323_ok : cell11323.linearCheck = true ∨ cell11323.check = true :=
  Or.inr (by decide +kernel)

def cell11324 : QuadraticCell :=
  ⟨48, ![10, 15, 19, 28, 29], ![126, 186, 234, 342, 354], 6544985/10^8, 206069248/10^8⟩
theorem cell11324_ok : cell11324.linearCheck = true ∨ cell11324.check = true :=
  Or.inl (by decide +kernel)

def cell11325 : QuadraticCell :=
  ⟨48, ![10, 15, 19, 29, 29], ![126, 186, 234, 354, 354], 6544985/10^8, 193546268/10^8⟩
theorem cell11325_ok : cell11325.linearCheck = true ∨ cell11325.check = true :=
  Or.inl (by decide +kernel)

def cell11326 : QuadraticCell :=
  ⟨48, ![10, 15, 20, 28, 28], ![126, 186, 246, 342, 342], 6544985/10^8, 217405127/10^8⟩
theorem cell11326_ok : cell11326.linearCheck = true ∨ cell11326.check = true :=
  Or.inr (by decide +kernel)

def cell11327 : QuadraticCell :=
  ⟨48, ![10, 15, 20, 28, 29], ![126, 186, 246, 342, 354], 6544985/10^8, 205059413/10^8⟩
theorem cell11327_ok : cell11327.linearCheck = true ∨ cell11327.check = true :=
  Or.inl (by decide +kernel)

def cell11328 : QuadraticCell :=
  ⟨48, ![10, 15, 20, 29, 29], ![126, 186, 246, 354, 354], 6544985/10^8, 192810638/10^8⟩
theorem cell11328_ok : cell11328.linearCheck = true ∨ cell11328.check = true :=
  Or.inl (by decide +kernel)

def cell11329 : QuadraticCell :=
  ⟨48, ![10, 15, 21, 28, 28], ![126, 186, 258, 342, 342], 6544985/10^8, 215228972/10^8⟩
theorem cell11329_ok : cell11329.linearCheck = true ∨ cell11329.check = true :=
  Or.inr (by decide +kernel)

def cell11330 : QuadraticCell :=
  ⟨48, ![10, 15, 21, 28, 29], ![126, 186, 258, 342, 354], 6544985/10^8, 203172308/10^8⟩
theorem cell11330_ok : cell11330.linearCheck = true ∨ cell11330.check = true :=
  Or.inl (by decide +kernel)

def cell11331 : QuadraticCell :=
  ⟨48, ![10, 15, 21, 29, 29], ![126, 186, 258, 354, 354], 6544985/10^8, 191250278/10^8⟩
theorem cell11331_ok : cell11331.linearCheck = true ∨ cell11331.check = true :=
  Or.inl (by decide +kernel)

def cell11332 : QuadraticCell :=
  ⟨48, ![11, 11, 11, 24, 24], ![138, 138, 138, 294, 294], 6544985/10^8, 297231706/10^8⟩
theorem cell11332_ok : cell11332.linearCheck = true ∨ cell11332.check = true :=
  Or.inl (by decide +kernel)

def cell11333 : QuadraticCell :=
  ⟨48, ![11, 11, 11, 24, 25], ![138, 138, 138, 294, 306], 6544985/10^8, 284287682/10^8⟩
theorem cell11333_ok : cell11333.linearCheck = true ∨ cell11333.check = true :=
  Or.inl (by decide +kernel)

def cell11334 : QuadraticCell :=
  ⟨48, ![11, 11, 11, 25, 25], ![138, 138, 138, 306, 306], 6544985/10^8, 271356760/10^8⟩
theorem cell11334_ok : cell11334.linearCheck = true ∨ cell11334.check = true :=
  Or.inr (by decide +kernel)

def cell11335 : QuadraticCell :=
  ⟨48, ![11, 11, 11, 27, 27], ![138, 138, 138, 330, 330], 6544985/10^8, 219201455/10^8⟩
theorem cell11335_ok : cell11335.linearCheck = true ∨ cell11335.check = true :=
  Or.inr (by decide +kernel)

def cell11336 : QuadraticCell :=
  ⟨48, ![11, 11, 12, 24, 24], ![138, 138, 150, 294, 294], 6544985/10^8, 301013960/10^8⟩
theorem cell11336_ok : cell11336.linearCheck = true ∨ cell11336.check = true :=
  Or.inl (by decide +kernel)

def cell11337 : QuadraticCell :=
  ⟨48, ![11, 11, 12, 24, 25], ![138, 138, 150, 294, 306], 6544985/10^8, 288162344/10^8⟩
theorem cell11337_ok : cell11337.linearCheck = true ∨ cell11337.check = true :=
  Or.inl (by decide +kernel)

def cell11338 : QuadraticCell :=
  ⟨48, ![11, 11, 12, 24, 26], ![138, 138, 150, 294, 318], 6544985/10^8, 275106936/10^8⟩
theorem cell11338_ok : cell11338.linearCheck = true ∨ cell11338.check = true :=
  Or.inr (by decide +kernel)

def cell11339 : QuadraticCell :=
  ⟨48, ![11, 11, 12, 25, 25], ![138, 138, 150, 306, 306], 6544985/10^8, 275332298/10^8⟩
theorem cell11339_ok : cell11339.linearCheck = true ∨ cell11339.check = true :=
  Or.inr (by decide +kernel)

def cell11340 : QuadraticCell :=
  ⟨48, ![11, 11, 13, 24, 24], ![138, 138, 162, 294, 294], 6544985/10^8, 303670787/10^8⟩
theorem cell11340_ok : cell11340.linearCheck = true ∨ cell11340.check = true :=
  Or.inl (by decide +kernel)

def cell11341 : QuadraticCell :=
  ⟨48, ![11, 11, 13, 24, 25], ![138, 138, 162, 294, 306], 6544985/10^8, 290936555/10^8⟩
theorem cell11341_ok : cell11341.linearCheck = true ∨ cell11341.check = true :=
  Or.inl (by decide +kernel)

def cell11342 : QuadraticCell :=
  ⟨48, ![11, 11, 13, 24, 26], ![138, 138, 162, 294, 318], 6544985/10^8, 277931110/10^8⟩
theorem cell11342_ok : cell11342.linearCheck = true ∨ cell11342.check = true :=
  Or.inl (by decide +kernel)

def cell11343 : QuadraticCell :=
  ⟨48, ![11, 11, 13, 25, 25], ![138, 138, 162, 306, 306], 6544985/10^8, 278234464/10^8⟩
theorem cell11343_ok : cell11343.linearCheck = true ∨ cell11343.check = true :=
  Or.inl (by decide +kernel)

def cell11344 : QuadraticCell :=
  ⟨48, ![11, 11, 14, 22, 26], ![138, 138, 174, 270, 318], 6544985/10^8, 303022156/10^8⟩
theorem cell11344_ok : cell11344.linearCheck = true ∨ cell11344.check = true :=
  Or.inl (by decide +kernel)

def cell11345 : QuadraticCell :=
  ⟨48, ![11, 11, 14, 22, 27], ![138, 138, 174, 270, 330], 6544985/10^8, 289943007/10^8⟩
theorem cell11345_ok : cell11345.linearCheck = true ∨ cell11345.check = true :=
  Or.inl (by decide +kernel)

def cell11346 : QuadraticCell :=
  ⟨48, ![11, 11, 14, 23, 26], ![138, 138, 174, 282, 318], 6544985/10^8, 291668747/10^8⟩
theorem cell11346_ok : cell11346.linearCheck = true ∨ cell11346.check = true :=
  Or.inl (by decide +kernel)

def cell11347 : QuadraticCell :=
  ⟨48, ![11, 11, 14, 23, 27], ![138, 138, 174, 282, 330], 6544985/10^8, 278588472/10^8⟩
theorem cell11347_ok : cell11347.linearCheck = true ∨ cell11347.check = true :=
  Or.inl (by decide +kernel)

def cell11348 : QuadraticCell :=
  ⟨48, ![11, 11, 14, 24, 24], ![138, 138, 174, 294, 294], 6544985/10^8, 305186544/10^8⟩
theorem cell11348_ok : cell11348.linearCheck = true ∨ cell11348.check = true :=
  Or.inl (by decide +kernel)

def cell11349 : QuadraticCell :=
  ⟨48, ![11, 11, 14, 24, 25], ![138, 138, 174, 294, 306], 6544985/10^8, 292594644/10^8⟩
theorem cell11349_ok : cell11349.linearCheck = true ∨ cell11349.check = true :=
  Or.inl (by decide +kernel)

def cell11350 : QuadraticCell :=
  ⟨48, ![11, 11, 14, 24, 26], ![138, 138, 174, 294, 318], 6544985/10^8, 279666316/10^8⟩
theorem cell11350_ok : cell11350.linearCheck = true ∨ cell11350.check = true :=
  Or.inl (by decide +kernel)

def cell11351 : QuadraticCell :=
  ⟨48, ![11, 11, 14, 25, 25], ![138, 138, 174, 306, 306], 6544985/10^8, 280047550/10^8⟩
theorem cell11351_ok : cell11351.linearCheck = true ∨ cell11351.check = true :=
  Or.inl (by decide +kernel)

def cell11352 : QuadraticCell :=
  ⟨48, ![11, 11, 14, 26, 29], ![138, 138, 174, 318, 354], 6544985/10^8, 215405273/10^8⟩
theorem cell11352_ok : cell11352.linearCheck = true ∨ cell11352.check = true :=
  Or.inr (by decide +kernel)

def cell11353 : QuadraticCell :=
  ⟨48, ![11, 11, 14, 27, 28], ![138, 138, 174, 330, 342], 6544985/10^8, 215098130/10^8⟩
theorem cell11353_ok : cell11353.linearCheck = true ∨ cell11353.check = true :=
  Or.inr (by decide +kernel)

def cell11354 : QuadraticCell :=
  ⟨48, ![11, 11, 14, 27, 29], ![138, 138, 174, 330, 354], 6544985/10^8, 202332199/10^8⟩
theorem cell11354_ok : cell11354.linearCheck = true ∨ cell11354.check = true :=
  Or.inl (by decide +kernel)

def cell11355 : QuadraticCell :=
  ⟨48, ![11, 11, 15, 22, 26], ![138, 138, 186, 270, 318], 6544985/10^8, 303112239/10^8⟩
theorem cell11355_ok : cell11355.linearCheck = true ∨ cell11355.check = true :=
  Or.inl (by decide +kernel)

def cell11356 : QuadraticCell :=
  ⟨48, ![11, 11, 15, 22, 27], ![138, 138, 186, 270, 330], 6544985/10^8, 290037153/10^8⟩
theorem cell11356_ok : cell11356.linearCheck = true ∨ cell11356.check = true :=
  Or.inl (by decide +kernel)

def cell11357 : QuadraticCell :=
  ⟨48, ![11, 11, 15, 23, 26], ![138, 138, 186, 282, 318], 6544985/10^8, 292055411/10^8⟩
theorem cell11357_ok : cell11357.linearCheck = true ∨ cell11357.check = true :=
  Or.inl (by decide +kernel)

def cell11358 : QuadraticCell :=
  ⟨48, ![11, 11, 15, 23, 27], ![138, 138, 186, 282, 330], 6544985/10^8, 278993265/10^8⟩
theorem cell11358_ok : cell11358.linearCheck = true ∨ cell11358.check = true :=
  Or.inl (by decide +kernel)

def cell11359 : QuadraticCell :=
  ⟨48, ![11, 11, 15, 24, 24], ![138, 138, 186, 294, 294], 6544985/10^8, 305552372/10^8⟩
theorem cell11359_ok : cell11359.linearCheck = true ∨ cell11359.check = true :=
  Or.inl (by decide +kernel)

def cell11360 : QuadraticCell :=
  ⟨48, ![11, 11, 15, 24, 25], ![138, 138, 186, 294, 306], 6544985/10^8, 293127311/10^8⟩
theorem cell11360_ok : cell11360.linearCheck = true ∨ cell11360.check = true :=
  Or.inl (by decide +kernel)

def cell11361 : QuadraticCell :=
  ⟨48, ![11, 11, 15, 24, 26], ![138, 138, 186, 294, 318], 6544985/10^8, 280303246/10^8⟩
theorem cell11361_ok : cell11361.linearCheck = true ∨ cell11361.check = true :=
  Or.inl (by decide +kernel)

def cell11362 : QuadraticCell :=
  ⟨48, ![11, 11, 15, 25, 25], ![138, 138, 186, 306, 306], 6544985/10^8, 280761811/10^8⟩
theorem cell11362_ok : cell11362.linearCheck = true ∨ cell11362.check = true :=
  Or.inl (by decide +kernel)

def cell11363 : QuadraticCell :=
  ⟨48, ![11, 11, 15, 26, 29], ![138, 138, 186, 318, 354], 6544985/10^8, 216231574/10^8⟩
theorem cell11363_ok : cell11363.linearCheck = true ∨ cell11363.check = true :=
  Or.inr (by decide +kernel)

def cell11364 : QuadraticCell :=
  ⟨48, ![11, 11, 15, 27, 28], ![138, 138, 186, 330, 342], 6544985/10^8, 216130601/10^8⟩
theorem cell11364_ok : cell11364.linearCheck = true ∨ cell11364.check = true :=
  Or.inr (by decide +kernel)

def cell11365 : QuadraticCell :=
  ⟨48, ![11, 11, 15, 27, 29], ![138, 138, 186, 330, 354], 6544985/10^8, 203211665/10^8⟩
theorem cell11365_ok : cell11365.linearCheck = true ∨ cell11365.check = true :=
  Or.inl (by decide +kernel)

def cell11366 : QuadraticCell :=
  ⟨48, ![11, 11, 16, 22, 26], ![138, 138, 198, 270, 318], 6544985/10^8, 302055095/10^8⟩
theorem cell11366_ok : cell11366.linearCheck = true ∨ cell11366.check = true :=
  Or.inl (by decide +kernel)

def cell11367 : QuadraticCell :=
  ⟨48, ![11, 11, 16, 22, 27], ![138, 138, 198, 270, 330], 6544985/10^8, 289009459/10^8⟩
theorem cell11367_ok : cell11367.linearCheck = true ∨ cell11367.check = true :=
  Or.inl (by decide +kernel)

def cell11368 : QuadraticCell :=
  ⟨48, ![11, 11, 16, 22, 28], ![138, 138, 198, 270, 342], 6544985/10^8, 275950390/10^8⟩
theorem cell11368_ok : cell11368.linearCheck = true ∨ cell11368.check = true :=
  Or.inr (by decide +kernel)

def cell11369 : QuadraticCell :=
  ⟨48, ![11, 11, 16, 23, 26], ![138, 138, 198, 282, 318], 6544985/10^8, 291315869/10^8⟩
theorem cell11369_ok : cell11369.linearCheck = true ∨ cell11369.check = true :=
  Or.inl (by decide +kernel)

def cell11370 : QuadraticCell :=
  ⟨48, ![11, 11, 16, 23, 27], ![138, 138, 198, 282, 330], 6544985/10^8, 278299265/10^8⟩
theorem cell11370_ok : cell11370.linearCheck = true ∨ cell11370.check = true :=
  Or.inl (by decide +kernel)

def cell11371 : QuadraticCell :=
  ⟨48, ![11, 11, 16, 24, 24], ![138, 138, 198, 294, 294], 6544985/10^8, 304766142/10^8⟩
theorem cell11371_ok : cell11371.linearCheck = true ∨ cell11371.check = true :=
  Or.inl (by decide +kernel)

def cell11372 : QuadraticCell :=
  ⟨48, ![11, 11, 16, 24, 25], ![138, 138, 198, 294, 306], 6544985/10^8, 292531581/10^8⟩
theorem cell11372_ok : cell11372.linearCheck = true ∨ cell11372.check = true :=
  Or.inl (by decide +kernel)

def cell11373 : QuadraticCell :=
  ⟨48, ![11, 11, 16, 24, 26], ![138, 138, 198, 294, 318], 6544985/10^8, 279838498/10^8⟩
theorem cell11373_ok : cell11373.linearCheck = true ∨ cell11373.check = true :=
  Or.inl (by decide +kernel)

def cell11374 : QuadraticCell :=
  ⟨48, ![11, 11, 16, 25, 25], ![138, 138, 198, 306, 306], 6544985/10^8, 280373423/10^8⟩
theorem cell11374_ok : cell11374.linearCheck = true ∨ cell11374.check = true :=
  Or.inl (by decide +kernel)

def cell11375 : QuadraticCell :=
  ⟨48, ![11, 11, 16, 26, 29], ![138, 138, 198, 318, 354], 6544985/10^8, 216137211/10^8⟩
theorem cell11375_ok : cell11375.linearCheck = true ∨ cell11375.check = true :=
  Or.inr (by decide +kernel)

def cell11376 : QuadraticCell :=
  ⟨48, ![11, 11, 16, 27, 28], ![138, 138, 198, 330, 342], 6544985/10^8, 216242851/10^8⟩
theorem cell11376_ok : cell11376.linearCheck = true ∨ cell11376.check = true :=
  Or.inr (by decide +kernel)

def cell11377 : QuadraticCell :=
  ⟨48, ![11, 11, 16, 27, 29], ![138, 138, 198, 330, 354], 6544985/10^8, 203221180/10^8⟩
theorem cell11377_ok : cell11377.linearCheck = true ∨ cell11377.check = true :=
  Or.inl (by decide +kernel)

def cell11378 : QuadraticCell :=
  ⟨48, ![11, 11, 17, 22, 26], ![138, 138, 210, 270, 318], 6544985/10^8, 299856842/10^8⟩
theorem cell11378_ok : cell11378.linearCheck = true ∨ cell11378.check = true :=
  Or.inl (by decide +kernel)

def cell11379 : QuadraticCell :=
  ⟨48, ![11, 11, 17, 22, 27], ![138, 138, 210, 270, 330], 6544985/10^8, 286865616/10^8⟩
theorem cell11379_ok : cell11379.linearCheck = true ∨ cell11379.check = true :=
  Or.inl (by decide +kernel)

def cell11380 : QuadraticCell :=
  ⟨48, ![11, 11, 17, 22, 28], ![138, 138, 210, 270, 342], 6544985/10^8, 273785864/10^8⟩
theorem cell11380_ok : cell11380.linearCheck = true ∨ cell11380.check = true :=
  Or.inr (by decide +kernel)

def cell11381 : QuadraticCell :=
  ⟨48, ![11, 11, 17, 23, 26], ![138, 138, 210, 282, 318], 6544985/10^8, 289454239/10^8⟩
theorem cell11381_ok : cell11381.linearCheck = true ∨ cell11381.check = true :=
  Or.inl (by decide +kernel)

def cell11382 : QuadraticCell :=
  ⟨48, ![11, 11, 17, 23, 27], ![138, 138, 210, 282, 330], 6544985/10^8, 276510165/10^8⟩
theorem cell11382_ok : cell11382.linearCheck = true ∨ cell11382.check = true :=
  Or.inr (by decide +kernel)

def cell11383 : QuadraticCell :=
  ⟨48, ![11, 11, 17, 24, 24], ![138, 138, 210, 294, 294], 6544985/10^8, 302832437/10^8⟩
theorem cell11383_ok : cell11383.linearCheck = true ∨ cell11383.check = true :=
  Or.inl (by decide +kernel)

def cell11384 : QuadraticCell :=
  ⟨48, ![11, 11, 17, 24, 25], ![138, 138, 210, 294, 306], 6544985/10^8, 290810785/10^8⟩
theorem cell11384_ok : cell11384.linearCheck = true ∨ cell11384.check = true :=
  Or.inl (by decide +kernel)

def cell11385 : QuadraticCell :=
  ⟨48, ![11, 11, 17, 24, 26], ![138, 138, 210, 294, 318], 6544985/10^8, 278274554/10^8⟩
theorem cell11385_ok : cell11385.linearCheck = true ∨ cell11385.check = true :=
  Or.inl (by decide +kernel)

def cell11386 : QuadraticCell :=
  ⟨48, ![11, 11, 17, 25, 25], ![138, 138, 210, 306, 306], 6544985/10^8, 278884466/10^8⟩
theorem cell11386_ok : cell11386.linearCheck = true ∨ cell11386.check = true :=
  Or.inl (by decide +kernel)

def cell11387 : QuadraticCell :=
  ⟨48, ![11, 11, 17, 26, 29], ![138, 138, 210, 318, 354], 6544985/10^8, 215122598/10^8⟩
theorem cell11387_ok : cell11387.linearCheck = true ∨ cell11387.check = true :=
  Or.inr (by decide +kernel)

def cell11388 : QuadraticCell :=
  ⟨48, ![11, 11, 17, 27, 28], ![138, 138, 210, 330, 342], 6544985/10^8, 215434394/10^8⟩
theorem cell11388_ok : cell11388.linearCheck = true ∨ cell11388.check = true :=
  Or.inr (by decide +kernel)

def cell11389 : QuadraticCell :=
  ⟨48, ![11, 11, 17, 27, 29], ![138, 138, 210, 330, 354], 6544985/10^8, 202360706/10^8⟩
theorem cell11389_ok : cell11389.linearCheck = true ∨ cell11389.check = true :=
  Or.inl (by decide +kernel)

def cell11390 : QuadraticCell :=
  ⟨48, ![11, 11, 18, 24, 24], ![138, 138, 222, 294, 294], 6544985/10^8, 299762581/10^8⟩
theorem cell11390_ok : cell11390.linearCheck = true ∨ cell11390.check = true :=
  Or.inl (by decide +kernel)

def cell11391 : QuadraticCell :=
  ⟨48, ![11, 11, 18, 24, 25], ![138, 138, 222, 294, 306], 6544985/10^8, 287974572/10^8⟩
theorem cell11391_ok : cell11391.linearCheck = true ∨ cell11391.check = true :=
  Or.inl (by decide +kernel)

def cell11392 : QuadraticCell :=
  ⟨48, ![11, 11, 18, 24, 26], ![138, 138, 222, 294, 318], 6544985/10^8, 275619796/10^8⟩
theorem cell11392_ok : cell11392.linearCheck = true ∨ cell11392.check = true :=
  Or.inr (by decide +kernel)

def cell11393 : QuadraticCell :=
  ⟨48, ![11, 11, 18, 25, 25], ![138, 138, 222, 306, 306], 6544985/10^8, 276302930/10^8⟩
theorem cell11393_ok : cell11393.linearCheck = true ∨ cell11393.check = true :=
  Or.inr (by decide +kernel)

def cell11394 : QuadraticCell :=
  ⟨48, ![11, 11, 18, 26, 29], ![138, 138, 222, 318, 354], 6544985/10^8, 213192151/10^8⟩
theorem cell11394_ok : cell11394.linearCheck = true ∨ cell11394.check = true :=
  Or.inr (by decide +kernel)

def cell11395 : QuadraticCell :=
  ⟨48, ![11, 11, 18, 27, 28], ![138, 138, 222, 330, 342], 6544985/10^8, 213708748/10^8⟩
theorem cell11395_ok : cell11395.linearCheck = true ∨ cell11395.check = true :=
  Or.inr (by decide +kernel)

def cell11396 : QuadraticCell :=
  ⟨48, ![11, 11, 18, 27, 29], ![138, 138, 222, 330, 354], 6544985/10^8, 200633928/10^8⟩
theorem cell11396_ok : cell11396.linearCheck = true ∨ cell11396.check = true :=
  Or.inl (by decide +kernel)

def cell11397 : QuadraticCell :=
  ⟨48, ![11, 11, 19, 24, 24], ![138, 138, 234, 294, 294], 6544985/10^8, 295574718/10^8⟩
theorem cell11397_ok : cell11397.linearCheck = true ∨ cell11397.check = true :=
  Or.inl (by decide +kernel)

def cell11398 : QuadraticCell :=
  ⟨48, ![11, 11, 19, 24, 25], ![138, 138, 234, 294, 306], 6544985/10^8, 284038974/10^8⟩
theorem cell11398_ok : cell11398.linearCheck = true ∨ cell11398.check = true :=
  Or.inl (by decide +kernel)

def cell11399 : QuadraticCell :=
  ⟨48, ![11, 11, 19, 24, 26], ![138, 138, 234, 294, 318], 6544985/10^8, 271888540/10^8⟩
theorem cell11399_ok : cell11399.linearCheck = true ∨ cell11399.check = true :=
  Or.inr (by decide +kernel)

def cell11400 : QuadraticCell :=
  ⟨48, ![11, 11, 19, 25, 25], ![138, 138, 234, 306, 306], 6544985/10^8, 272642750/10^8⟩
theorem cell11400_ok : cell11400.linearCheck = true ∨ cell11400.check = true :=
  Or.inr (by decide +kernel)

def cell11401 : QuadraticCell :=
  ⟨48, ![11, 11, 19, 26, 29], ![138, 138, 234, 318, 354], 6544985/10^8, 210354285/10^8⟩
theorem cell11401_ok : cell11401.linearCheck = true ∨ cell11401.check = true :=
  Or.inl (by decide +kernel)

def cell11402 : QuadraticCell :=
  ⟨48, ![11, 11, 19, 27, 28], ![138, 138, 234, 330, 342], 6544985/10^8, 211073434/10^8⟩
theorem cell11402_ok : cell11402.linearCheck = true ∨ cell11402.check = true :=
  Or.inl (by decide +kernel)

def cell11403 : QuadraticCell :=
  ⟨48, ![11, 11, 19, 27, 29], ![138, 138, 234, 330, 354], 6544985/10^8, 198048246/10^8⟩
theorem cell11403_ok : cell11403.linearCheck = true ∨ cell11403.check = true :=
  Or.inl (by decide +kernel)

def cell11404 : QuadraticCell :=
  ⟨48, ![11, 11, 21, 27, 27], ![138, 138, 258, 330, 330], 6544985/10^8, 215498599/10^8⟩
theorem cell11404_ok : cell11404.linearCheck = true ∨ cell11404.check = true :=
  Or.inr (by decide +kernel)

def cell11405 : QuadraticCell :=
  ⟨48, ![11, 12, 16, 27, 29], ![138, 150, 198, 330, 354], 6544985/10^8, 210424095/10^8⟩
theorem cell11405_ok : cell11405.linearCheck = true ∨ cell11405.check = true :=
  Or.inl (by decide +kernel)

def cell11406 : QuadraticCell :=
  ⟨48, ![11, 12, 16, 28, 28], ![138, 150, 198, 342, 342], 6544985/10^8, 210465735/10^8⟩
theorem cell11406_ok : cell11406.linearCheck = true ∨ cell11406.check = true :=
  Or.inl (by decide +kernel)

def cell11407 : QuadraticCell :=
  ⟨48, ![11, 12, 16, 28, 29], ![138, 150, 198, 342, 354], 6544985/10^8, 197394679/10^8⟩
theorem cell11407_ok : cell11407.linearCheck = true ∨ cell11407.check = true :=
  Or.inl (by decide +kernel)

def cell11408 : QuadraticCell :=
  ⟨48, ![11, 12, 16, 29, 29], ![138, 150, 198, 354, 354], 6544985/10^8, 184324981/10^8⟩
theorem cell11408_ok : cell11408.linearCheck = true ∨ cell11408.check = true :=
  Or.inl (by decide +kernel)

def cell11409 : QuadraticCell :=
  ⟨48, ![11, 12, 17, 27, 29], ![138, 150, 210, 330, 354], 6544985/10^8, 210239856/10^8⟩
theorem cell11409_ok : cell11409.linearCheck = true ∨ cell11409.check = true :=
  Or.inl (by decide +kernel)

def cell11410 : QuadraticCell :=
  ⟨48, ![11, 12, 17, 28, 28], ![138, 150, 210, 342, 342], 6544985/10^8, 210387713/10^8⟩
theorem cell11410_ok : cell11410.linearCheck = true ∨ cell11410.check = true :=
  Or.inl (by decide +kernel)

def cell11411 : QuadraticCell :=
  ⟨48, ![11, 12, 17, 28, 29], ![138, 150, 210, 342, 354], 6544985/10^8, 197311488/10^8⟩
theorem cell11411_ok : cell11411.linearCheck = true ∨ cell11411.check = true :=
  Or.inl (by decide +kernel)

def cell11412 : QuadraticCell :=
  ⟨48, ![11, 12, 17, 29, 29], ![138, 150, 210, 354, 354], 6544985/10^8, 184235889/10^8⟩
theorem cell11412_ok : cell11412.linearCheck = true ∨ cell11412.check = true :=
  Or.inl (by decide +kernel)

def cell11413 : QuadraticCell :=
  ⟨48, ![11, 12, 18, 26, 30], ![138, 150, 222, 318, 366], 6544985/10^8, 208483099/10^8⟩
theorem cell11413_ok : cell11413.linearCheck = true ∨ cell11413.check = true :=
  Or.inl (by decide +kernel)

def cell11414 : QuadraticCell :=
  ⟨48, ![11, 12, 18, 26, 31], ![138, 150, 222, 318, 378], 6544985/10^8, 195699710/10^8⟩
theorem cell11414_ok : cell11414.linearCheck = true ∨ cell11414.check = true :=
  Or.inl (by decide +kernel)

def cell11415 : QuadraticCell :=
  ⟨48, ![11, 12, 18, 27, 29], ![138, 150, 222, 330, 354], 6544985/10^8, 209157574/10^8⟩
theorem cell11415_ok : cell11415.linearCheck = true ∨ cell11415.check = true :=
  Or.inl (by decide +kernel)

def cell11416 : QuadraticCell :=
  ⟨48, ![11, 12, 18, 27, 30], ![138, 150, 222, 330, 366], 6544985/10^8, 196095596/10^8⟩
theorem cell11416_ok : cell11416.linearCheck = true ∨ cell11416.check = true :=
  Or.inl (by decide +kernel)

def cell11417 : QuadraticCell :=
  ⟨48, ![11, 12, 18, 27, 31], ![138, 150, 222, 330, 378], 6544985/10^8, 183256692/10^8⟩
theorem cell11417_ok : cell11417.linearCheck = true ∨ cell11417.check = true :=
  Or.inl (by decide +kernel)

def cell11418 : QuadraticCell :=
  ⟨48, ![11, 12, 18, 28, 28], ![138, 150, 222, 342, 342], 6544985/10^8, 209411045/10^8⟩
theorem cell11418_ok : cell11418.linearCheck = true ∨ cell11418.check = true :=
  Or.inl (by decide +kernel)

def cell11419 : QuadraticCell :=
  ⟨48, ![11, 12, 18, 28, 29], ![138, 150, 222, 342, 354], 6544985/10^8, 196383518/10^8⟩
theorem cell11419_ok : cell11419.linearCheck = true ∨ cell11419.check = true :=
  Or.inl (by decide +kernel)

def cell11420 : QuadraticCell :=
  ⟨48, ![11, 12, 18, 29, 29], ![138, 150, 222, 354, 354], 6544985/10^8, 183363552/10^8⟩
theorem cell11420_ok : cell11420.linearCheck = true ∨ cell11420.check = true :=
  Or.inl (by decide +kernel)

def cell11421 : QuadraticCell :=
  ⟨48, ![11, 12, 19, 26, 29], ![138, 150, 234, 318, 354], 6544985/10^8, 219274077/10^8⟩
theorem cell11421_ok : cell11421.linearCheck = true ∨ cell11421.check = true :=
  Or.inr (by decide +kernel)

def cell11422 : QuadraticCell :=
  ⟨48, ![11, 12, 19, 26, 30], ![138, 150, 234, 318, 366], 6544985/10^8, 206194624/10^8⟩
theorem cell11422_ok : cell11422.linearCheck = true ∨ cell11422.check = true :=
  Or.inl (by decide +kernel)

def cell11423 : QuadraticCell :=
  ⟨48, ![11, 12, 19, 26, 31], ![138, 150, 234, 318, 378], 6544985/10^8, 193259921/10^8⟩
theorem cell11423_ok : cell11423.linearCheck = true ∨ cell11423.check = true :=
  Or.inl (by decide +kernel)

def cell11424 : QuadraticCell :=
  ⟨48, ![11, 12, 19, 27, 29], ![138, 150, 234, 330, 354], 6544985/10^8, 207181917/10^8⟩
theorem cell11424_ok : cell11424.linearCheck = true ∨ cell11424.check = true :=
  Or.inl (by decide +kernel)

def cell11425 : QuadraticCell :=
  ⟨48, ![11, 12, 19, 27, 30], ![138, 150, 234, 330, 366], 6544985/10^8, 194102050/10^8⟩
theorem cell11425_ok : cell11425.linearCheck = true ∨ cell11425.check = true :=
  Or.inl (by decide +kernel)

def cell11426 : QuadraticCell :=
  ⟨48, ![11, 12, 19, 27, 31], ![138, 150, 234, 330, 378], 6544985/10^8, 181121888/10^8⟩
theorem cell11426_ok : cell11426.linearCheck = true ∨ cell11426.check = true :=
  Or.inl (by decide +kernel)

def cell11427 : QuadraticCell :=
  ⟨48, ![11, 12, 19, 28, 28], ![138, 150, 234, 342, 342], 6544985/10^8, 207539946/10^8⟩
theorem cell11427_ok : cell11427.linearCheck = true ∨ cell11427.check = true :=
  Or.inl (by decide +kernel)

def cell11428 : QuadraticCell :=
  ⟨48, ![11, 12, 19, 28, 29], ![138, 150, 234, 342, 354], 6544985/10^8, 194614745/10^8⟩
theorem cell11428_ok : cell11428.linearCheck = true ∨ cell11428.check = true :=
  Or.inl (by decide +kernel)

def cell11429 : QuadraticCell :=
  ⟨48, ![11, 12, 19, 29, 29], ![138, 150, 234, 354, 354], 6544985/10^8, 181711789/10^8⟩
theorem cell11429_ok : cell11429.linearCheck = true ∨ cell11429.check = true :=
  Or.inl (by decide +kernel)

def cell11430 : QuadraticCell :=
  ⟨48, ![11, 12, 20, 26, 29], ![138, 150, 246, 318, 354], 6544985/10^8, 216091863/10^8⟩
theorem cell11430_ok : cell11430.linearCheck = true ∨ cell11430.check = true :=
  Or.inr (by decide +kernel)

def cell11431 : QuadraticCell :=
  ⟨48, ![11, 12, 20, 27, 28], ![138, 150, 246, 330, 342], 6544985/10^8, 217148549/10^8⟩
theorem cell11431_ok : cell11431.linearCheck = true ∨ cell11431.check = true :=
  Or.inr (by decide +kernel)

def cell11432 : QuadraticCell :=
  ⟨48, ![11, 12, 20, 27, 29], ![138, 150, 246, 330, 354], 6544985/10^8, 204321416/10^8⟩
theorem cell11432_ok : cell11432.linearCheck = true ∨ cell11432.check = true :=
  Or.inl (by decide +kernel)

def cell11433 : QuadraticCell :=
  ⟨48, ![11, 12, 20, 28, 28], ![138, 150, 246, 342, 342], 6544985/10^8, 204782493/10^8⟩
theorem cell11433_ok : cell11433.linearCheck = true ∨ cell11433.check = true :=
  Or.inl (by decide +kernel)

def cell11434 : QuadraticCell :=
  ⟨48, ![11, 12, 20, 28, 29], ![138, 150, 246, 342, 354], 6544985/10^8, 192012749/10^8⟩
theorem cell11434_ok : cell11434.linearCheck = true ∨ cell11434.check = true :=
  Or.inl (by decide +kernel)

def cell11435 : QuadraticCell :=
  ⟨48, ![11, 12, 20, 29, 29], ![138, 150, 246, 354, 354], 6544985/10^8, 179287834/10^8⟩
theorem cell11435_ok : cell11435.linearCheck = true ∨ cell11435.check = true :=
  Or.inl (by decide +kernel)

def cell11436 : QuadraticCell :=
  ⟨48, ![11, 12, 21, 26, 29], ![138, 150, 258, 318, 354], 6544985/10^8, 211995729/10^8⟩
theorem cell11436_ok : cell11436.linearCheck = true ∨ cell11436.check = true :=
  Or.inl (by decide +kernel)

def cell11437 : QuadraticCell :=
  ⟨48, ![11, 12, 21, 27, 28], ![138, 150, 258, 330, 342], 6544985/10^8, 213238977/10^8⟩
theorem cell11437_ok : cell11437.linearCheck = true ∨ cell11437.check = true :=
  Or.inr (by decide +kernel)

def cell11438 : QuadraticCell :=
  ⟨48, ![11, 12, 21, 27, 29], ![138, 150, 258, 330, 354], 6544985/10^8, 200588416/10^8⟩
theorem cell11438_ok : cell11438.linearCheck = true ∨ cell11438.check = true :=
  Or.inl (by decide +kernel)

def cell11439 : QuadraticCell :=
  ⟨48, ![11, 12, 21, 28, 28], ![138, 150, 258, 342, 342], 6544985/10^8, 201150590/10^8⟩
theorem cell11439_ok : cell11439.linearCheck = true ∨ cell11439.check = true :=
  Or.inl (by decide +kernel)

def cell11440 : QuadraticCell :=
  ⟨48, ![11, 12, 21, 28, 29], ![138, 150, 258, 342, 354], 6544985/10^8, 188588677/10^8⟩
theorem cell11440_ok : cell11440.linearCheck = true ∨ cell11440.check = true :=
  Or.inl (by decide +kernel)

def cell11441 : QuadraticCell :=
  ⟨48, ![11, 12, 21, 29, 29], ![138, 150, 258, 354, 354], 6544985/10^8, 176102310/10^8⟩
theorem cell11441_ok : cell11441.linearCheck = true ∨ cell11441.check = true :=
  Or.inl (by decide +kernel)

def cell11442 : QuadraticCell :=
  ⟨48, ![11, 13, 16, 27, 29], ![138, 162, 198, 330, 354], 6544985/10^8, 216757409/10^8⟩
theorem cell11442_ok : cell11442.linearCheck = true ∨ cell11442.check = true :=
  Or.inr (by decide +kernel)

def cell11443 : QuadraticCell :=
  ⟨48, ![11, 13, 16, 28, 28], ![138, 162, 198, 342, 342], 6544985/10^8, 216890402/10^8⟩
theorem cell11443_ok : cell11443.linearCheck = true ∨ cell11443.check = true :=
  Or.inr (by decide +kernel)

def cell11444 : QuadraticCell :=
  ⟨48, ![11, 13, 16, 28, 29], ![138, 162, 198, 342, 354], 6544985/10^8, 203811622/10^8⟩
theorem cell11444_ok : cell11444.linearCheck = true ∨ cell11444.check = true :=
  Or.inl (by decide +kernel)

def cell11445 : QuadraticCell :=
  ⟨48, ![11, 13, 16, 29, 29], ![138, 162, 198, 354, 354], 6544985/10^8, 190733096/10^8⟩
theorem cell11445_ok : cell11445.linearCheck = true ∨ cell11445.check = true :=
  Or.inl (by decide +kernel)

def cell11446 : QuadraticCell :=
  ⟨48, ![11, 13, 17, 27, 29], ![138, 162, 210, 330, 354], 6544985/10^8, 217261663/10^8⟩
theorem cell11446_ok : cell11446.linearCheck = true ∨ cell11446.check = true :=
  Or.inr (by decide +kernel)

def cell11447 : QuadraticCell :=
  ⟨48, ![11, 13, 17, 28, 28], ![138, 162, 210, 342, 342], 6544985/10^8, 217497055/10^8⟩
theorem cell11447_ok : cell11447.linearCheck = true ∨ cell11447.check = true :=
  Or.inr (by decide +kernel)

def cell11448 : QuadraticCell :=
  ⟨48, ![11, 13, 17, 28, 29], ![138, 162, 210, 342, 354], 6544985/10^8, 204457086/10^8⟩
theorem cell11448_ok : cell11448.linearCheck = true ∨ cell11448.check = true :=
  Or.inl (by decide +kernel)

def cell11449 : QuadraticCell :=
  ⟨48, ![11, 13, 17, 29, 29], ![138, 162, 210, 354, 354], 6544985/10^8, 191422665/10^8⟩
theorem cell11449_ok : cell11449.linearCheck = true ∨ cell11449.check = true :=
  Or.inl (by decide +kernel)

def cell11450 : QuadraticCell :=
  ⟨48, ![11, 13, 18, 26, 30], ![138, 162, 222, 318, 366], 6544985/10^8, 215913810/10^8⟩
theorem cell11450_ok : cell11450.linearCheck = true ∨ cell11450.check = true :=
  Or.inr (by decide +kernel)

def cell11451 : QuadraticCell :=
  ⟨48, ![11, 13, 18, 26, 31], ![138, 162, 222, 318, 378], 6544985/10^8, 203002393/10^8⟩
theorem cell11451_ok : cell11451.linearCheck = true ∨ cell11451.check = true :=
  Or.inl (by decide +kernel)

def cell11452 : QuadraticCell :=
  ⟨48, ![11, 13, 18, 27, 29], ![138, 162, 222, 330, 354], 6544985/10^8, 216841448/10^8⟩
theorem cell11452_ok : cell11452.linearCheck = true ∨ cell11452.check = true :=
  Or.inr (by decide +kernel)

def cell11453 : QuadraticCell :=
  ⟨48, ![11, 13, 18, 27, 30], ![138, 162, 222, 330, 366], 6544985/10^8, 203760850/10^8⟩
theorem cell11453_ok : cell11453.linearCheck = true ∨ cell11453.check = true :=
  Or.inl (by decide +kernel)

def cell11454 : QuadraticCell :=
  ⟨48, ![11, 13, 18, 27, 31], ![138, 162, 222, 330, 378], 6544985/10^8, 190803671/10^8⟩
theorem cell11454_ok : cell11454.linearCheck = true ∨ cell11454.check = true :=
  Or.inl (by decide +kernel)

def cell11455 : QuadraticCell :=
  ⟨48, ![11, 13, 18, 28, 28], ![138, 162, 222, 342, 342], 6544985/10^8, 217178395/10^8⟩
theorem cell11455_ok : cell11455.linearCheck = true ∨ cell11455.check = true :=
  Or.inr (by decide +kernel)

def cell11456 : QuadraticCell :=
  ⟨48, ![11, 13, 18, 28, 29], ![138, 162, 222, 342, 354], 6544985/10^8, 204227454/10^8⟩
theorem cell11456_ok : cell11456.linearCheck = true ∨ cell11456.check = true :=
  Or.inl (by decide +kernel)

def cell11457 : QuadraticCell :=
  ⟨48, ![11, 13, 18, 29, 29], ![138, 162, 222, 354, 354], 6544985/10^8, 191294161/10^8⟩
theorem cell11457_ok : cell11457.linearCheck = true ∨ cell11457.check = true :=
  Or.inl (by decide +kernel)

def cell11458 : QuadraticCell :=
  ⟨48, ![11, 13, 19, 26, 30], ![138, 162, 234, 318, 366], 6544985/10^8, 214270319/10^8⟩
theorem cell11458_ok : cell11458.linearCheck = true ∨ cell11458.check = true :=
  Or.inr (by decide +kernel)

def cell11459 : QuadraticCell :=
  ⟨48, ![11, 13, 19, 26, 31], ![138, 162, 234, 318, 378], 6544985/10^8, 201253491/10^8⟩
theorem cell11459_ok : cell11459.linearCheck = true ∨ cell11459.check = true :=
  Or.inl (by decide +kernel)

def cell11460 : QuadraticCell :=
  ⟨48, ![11, 13, 19, 27, 29], ![138, 162, 234, 330, 354], 6544985/10^8, 215498598/10^8⟩
theorem cell11460_ok : cell11460.linearCheck = true ∨ cell11460.check = true :=
  Or.inr (by decide +kernel)

def cell11461 : QuadraticCell :=
  ⟨48, ![11, 13, 19, 27, 30], ![138, 162, 234, 330, 366], 6544985/10^8, 202441555/10^8⟩
theorem cell11461_ok : cell11461.linearCheck = true ∨ cell11461.check = true :=
  Or.inl (by decide +kernel)

def cell11462 : QuadraticCell :=
  ⟨48, ![11, 13, 19, 27, 31], ![138, 162, 234, 330, 378], 6544985/10^8, 189394139/10^8⟩
theorem cell11462_ok : cell11462.linearCheck = true ∨ cell11462.check = true :=
  Or.inl (by decide +kernel)

def cell11463 : QuadraticCell :=
  ⟨48, ![11, 13, 19, 28, 28], ![138, 162, 234, 342, 342], 6544985/10^8, 215935811/10^8⟩
theorem cell11463_ok : cell11463.linearCheck = true ∨ cell11463.check = true :=
  Or.inr (by decide +kernel)

def cell11464 : QuadraticCell :=
  ⟨48, ![11, 13, 19, 28, 29], ![138, 162, 234, 342, 354], 6544985/10^8, 203123710/10^8⟩
theorem cell11464_ok : cell11464.linearCheck = true ∨ cell11464.check = true :=
  Or.inl (by decide +kernel)

def cell11465 : QuadraticCell :=
  ⟨48, ![11, 13, 19, 29, 29], ![138, 162, 234, 354, 354], 6544985/10^8, 190348139/10^8⟩
theorem cell11465_ok : cell11465.linearCheck = true ∨ cell11465.check = true :=
  Or.inl (by decide +kernel)

def cell11466 : QuadraticCell :=
  ⟨48, ![11, 13, 20, 27, 29], ![138, 162, 246, 330, 354], 6544985/10^8, 213238977/10^8⟩
theorem cell11466_ok : cell11466.linearCheck = true ∨ cell11466.check = true :=
  Or.inr (by decide +kernel)

def cell11467 : QuadraticCell :=
  ⟨48, ![11, 13, 20, 28, 28], ![138, 162, 246, 342, 342], 6544985/10^8, 213774732/10^8⟩
theorem cell11467_ok : cell11467.linearCheck = true ∨ cell11467.check = true :=
  Or.inr (by decide +kernel)

def cell11468 : QuadraticCell :=
  ⟨48, ![11, 13, 20, 28, 29], ![138, 162, 246, 342, 354], 6544985/10^8, 201150589/10^8⟩
theorem cell11468_ok : cell11468.linearCheck = true ∨ cell11468.check = true :=
  Or.inl (by decide +kernel)

def cell11469 : QuadraticCell :=
  ⟨48, ![11, 13, 20, 29, 29], ![138, 162, 246, 354, 354], 6544985/10^8, 188588676/10^8⟩
theorem cell11469_ok : cell11469.linearCheck = true ∨ cell11469.check = true :=
  Or.inl (by decide +kernel)

def cell11470 : QuadraticCell :=
  ⟨48, ![11, 13, 21, 27, 29], ![138, 162, 258, 330, 354], 6544985/10^8, 210072453/10^8⟩
theorem cell11470_ok : cell11470.linearCheck = true ∨ cell11470.check = true :=
  Or.inl (by decide +kernel)

def cell11471 : QuadraticCell :=
  ⟨48, ![11, 13, 21, 28, 28], ![138, 162, 258, 342, 342], 6544985/10^8, 210704602/10^8⟩
theorem cell11471_ok : cell11471.linearCheck = true ∨ cell11471.check = true :=
  Or.inl (by decide +kernel)

def cell11472 : QuadraticCell :=
  ⟨48, ![11, 13, 21, 28, 29], ![138, 162, 258, 342, 354], 6544985/10^8, 198316554/10^8⟩
theorem cell11472_ok : cell11472.linearCheck = true ∨ cell11472.check = true :=
  Or.inl (by decide +kernel)

def cell11473 : QuadraticCell :=
  ⟨48, ![11, 13, 21, 29, 29], ![138, 162, 258, 354, 354], 6544985/10^8, 186023352/10^8⟩
theorem cell11473_ok : cell11473.linearCheck = true ∨ cell11473.check = true :=
  Or.inl (by decide +kernel)

def cell11474 : QuadraticCell :=
  ⟨48, ![11, 14, 18, 28, 29], ![138, 174, 222, 342, 354], 6544985/10^8, 211229744/10^8⟩
theorem cell11474_ok : cell11474.linearCheck = true ∨ cell11474.check = true :=
  Or.inl (by decide +kernel)

def cell11475 : QuadraticCell :=
  ⟨48, ![11, 14, 18, 29, 29], ![138, 174, 222, 354, 354], 6544985/10^8, 198422911/10^8⟩
theorem cell11475_ok : cell11475.linearCheck = true ∨ cell11475.check = true :=
  Or.inl (by decide +kernel)

def cell11476 : QuadraticCell :=
  ⟨48, ![11, 14, 19, 28, 29], ![138, 174, 234, 342, 354], 6544985/10^8, 210807692/10^8⟩
theorem cell11476_ok : cell11476.linearCheck = true ∨ cell11476.check = true :=
  Or.inl (by decide +kernel)

def cell11477 : QuadraticCell :=
  ⟨48, ![11, 14, 19, 29, 29], ![138, 174, 234, 354, 354], 6544985/10^8, 198197123/10^8⟩
theorem cell11477_ok : cell11477.linearCheck = true ∨ cell11477.check = true :=
  Or.inl (by decide +kernel)

def cell11478 : QuadraticCell :=
  ⟨48, ![11, 14, 20, 28, 29], ![138, 174, 246, 342, 354], 6544985/10^8, 209485506/10^8⟩
theorem cell11478_ok : cell11478.linearCheck = true ∨ cell11478.check = true :=
  Or.inl (by decide +kernel)

def cell11479 : QuadraticCell :=
  ⟨48, ![11, 14, 20, 29, 29], ![138, 174, 246, 354, 354], 6544985/10^8, 197122678/10^8⟩
theorem cell11479_ok : cell11479.linearCheck = true ∨ cell11479.check = true :=
  Or.inl (by decide +kernel)

def cell11480 : QuadraticCell :=
  ⟨48, ![11, 14, 21, 28, 28], ![138, 174, 258, 342, 342], 6544985/10^8, 219450051/10^8⟩
theorem cell11480_ok : cell11480.linearCheck = true ∨ cell11480.check = true :=
  Or.inr (by decide +kernel)

def cell11481 : QuadraticCell :=
  ⟨48, ![11, 14, 21, 28, 29], ![138, 174, 258, 342, 354], 6544985/10^8, 207268895/10^8⟩
theorem cell11481_ok : cell11481.linearCheck = true ∨ cell11481.check = true :=
  Or.inl (by decide +kernel)

def cell11482 : QuadraticCell :=
  ⟨48, ![11, 14, 21, 29, 29], ![138, 174, 258, 354, 354], 6544985/10^8, 195204176/10^8⟩
theorem cell11482_ok : cell11482.linearCheck = true ∨ cell11482.check = true :=
  Or.inl (by decide +kernel)

def cell11483 : QuadraticCell :=
  ⟨48, ![11, 15, 18, 28, 29], ![138, 186, 222, 342, 354], 6544985/10^8, 217357229/10^8⟩
theorem cell11483_ok : cell11483.linearCheck = true ∨ cell11483.check = true :=
  Or.inr (by decide +kernel)

def cell11484 : QuadraticCell :=
  ⟨48, ![11, 15, 18, 29, 29], ![138, 186, 222, 354, 354], 6544985/10^8, 204717470/10^8⟩
theorem cell11484_ok : cell11484.linearCheck = true ∨ cell11484.check = true :=
  Or.inl (by decide +kernel)

def cell11485 : QuadraticCell :=
  ⟨48, ![11, 15, 19, 28, 29], ![138, 186, 234, 342, 354], 6544985/10^8, 217629047/10^8⟩
theorem cell11485_ok : cell11485.linearCheck = true ∨ cell11485.check = true :=
  Or.inr (by decide +kernel)

def cell11486 : QuadraticCell :=
  ⟨48, ![11, 15, 19, 29, 29], ![138, 186, 234, 354, 354], 6544985/10^8, 205221951/10^8⟩
theorem cell11486_ok : cell11486.linearCheck = true ∨ cell11486.check = true :=
  Or.inl (by decide +kernel)

def cell11487 : QuadraticCell :=
  ⟨48, ![11, 15, 20, 28, 29], ![138, 186, 246, 342, 354], 6544985/10^8, 216975081/10^8⟩
theorem cell11487_ok : cell11487.linearCheck = true ∨ cell11487.check = true :=
  Or.inr (by decide +kernel)

def cell11488 : QuadraticCell :=
  ⟨48, ![11, 15, 20, 29, 29], ![138, 186, 246, 354, 354], 6544985/10^8, 204848211/10^8⟩
theorem cell11488_ok : cell11488.linearCheck = true ∨ cell11488.check = true :=
  Or.inl (by decide +kernel)

def cell11489 : QuadraticCell :=
  ⟨48, ![11, 15, 21, 28, 29], ![138, 186, 258, 342, 354], 6544985/10^8, 215398188/10^8⟩
theorem cell11489_ok : cell11489.linearCheck = true ∨ cell11489.check = true :=
  Or.inr (by decide +kernel)

def cell11490 : QuadraticCell :=
  ⟨48, ![11, 15, 21, 29, 29], ![138, 186, 258, 354, 354], 6544985/10^8, 203597853/10^8⟩
theorem cell11490_ok : cell11490.linearCheck = true ∨ cell11490.check = true :=
  Or.inl (by decide +kernel)

def cell11491 : QuadraticCell :=
  ⟨48, ![12, 12, 16, 27, 29], ![150, 150, 198, 330, 354], 6544985/10^8, 218174144/10^8⟩
theorem cell11491_ok : cell11491.linearCheck = true ∨ cell11491.check = true :=
  Or.inr (by decide +kernel)

def cell11492 : QuadraticCell :=
  ⟨48, ![12, 12, 16, 28, 28], ![150, 150, 198, 342, 342], 6544985/10^8, 218299569/10^8⟩
theorem cell11492_ok : cell11492.linearCheck = true ∨ cell11492.check = true :=
  Or.inr (by decide +kernel)

def cell11493 : QuadraticCell :=
  ⟨48, ![12, 12, 16, 28, 29], ![150, 150, 198, 342, 354], 6544985/10^8, 205219916/10^8⟩
theorem cell11493_ok : cell11493.linearCheck = true ∨ cell11493.check = true :=
  Or.inl (by decide +kernel)

def cell11494 : QuadraticCell :=
  ⟨48, ![12, 12, 16, 29, 29], ![150, 150, 198, 354, 354], 6544985/10^8, 192140396/10^8⟩
theorem cell11494_ok : cell11494.linearCheck = true ∨ cell11494.check = true :=
  Or.inl (by decide +kernel)

def cell11495 : QuadraticCell :=
  ⟨48, ![12, 12, 17, 27, 29], ![150, 150, 210, 330, 354], 6544985/10^8, 218618262/10^8⟩
theorem cell11495_ok : cell11495.linearCheck = true ∨ cell11495.check = true :=
  Or.inr (by decide +kernel)

def cell11496 : QuadraticCell :=
  ⟨48, ![12, 12, 17, 28, 28], ![150, 150, 210, 342, 342], 6544985/10^8, 218845506/10^8⟩
theorem cell11496_ok : cell11496.linearCheck = true ∨ cell11496.check = true :=
  Or.inr (by decide +kernel)

def cell11497 : QuadraticCell :=
  ⟨48, ![12, 12, 17, 28, 29], ![150, 150, 210, 342, 354], 6544985/10^8, 205800554/10^8⟩
theorem cell11497_ok : cell11497.linearCheck = true ∨ cell11497.check = true :=
  Or.inl (by decide +kernel)

def cell11498 : QuadraticCell :=
  ⟨48, ![12, 12, 17, 29, 29], ![150, 150, 210, 354, 354], 6544985/10^8, 192760436/10^8⟩
theorem cell11498_ok : cell11498.linearCheck = true ∨ cell11498.check = true :=
  Or.inl (by decide +kernel)

def cell11499 : QuadraticCell :=
  ⟨48, ![12, 12, 18, 26, 30], ![150, 150, 222, 318, 366], 6544985/10^8, 217230998/10^8⟩
theorem cell11499_ok : cell11499.linearCheck = true ∨ cell11499.check = true :=
  Or.inr (by decide +kernel)

def cell11500 : QuadraticCell :=
  ⟨48, ![12, 12, 18, 26, 31], ![150, 150, 222, 318, 378], 6544985/10^8, 204330591/10^8⟩
theorem cell11500_ok : cell11500.linearCheck = true ∨ cell11500.check = true :=
  Or.inl (by decide +kernel)

def cell11501 : QuadraticCell :=
  ⟨48, ![12, 12, 18, 27, 29], ![150, 150, 222, 330, 354], 6544985/10^8, 218133018/10^8⟩
theorem cell11501_ok : cell11501.linearCheck = true ∨ cell11501.check = true :=
  Or.inr (by decide +kernel)

def cell11502 : QuadraticCell :=
  ⟨48, ![12, 12, 18, 27, 30], ![150, 150, 222, 330, 366], 6544985/10^8, 205052749/10^8⟩
theorem cell11502_ok : cell11502.linearCheck = true ∨ cell11502.check = true :=
  Or.inl (by decide +kernel)

def cell11503 : QuadraticCell :=
  ⟨48, ![12, 12, 18, 27, 31], ![150, 150, 222, 330, 378], 6544985/10^8, 192105889/10^8⟩
theorem cell11503_ok : cell11503.linearCheck = true ∨ cell11503.check = true :=
  Or.inl (by decide +kernel)

def cell11504 : QuadraticCell :=
  ⟨48, ![12, 12, 18, 28, 28], ![150, 150, 222, 342, 342], 6544985/10^8, 218461272/10^8⟩
theorem cell11504_ok : cell11504.linearCheck = true ∨ cell11504.check = true :=
  Or.inr (by decide +kernel)

def cell11505 : QuadraticCell :=
  ⟨48, ![12, 12, 18, 28, 29], ![150, 150, 222, 342, 354], 6544985/10^8, 205500624/10^8⟩
theorem cell11505_ok : cell11505.linearCheck = true ∨ cell11505.check = true :=
  Or.inl (by decide +kernel)

def cell11506 : QuadraticCell :=
  ⟨48, ![12, 12, 18, 29, 29], ![150, 150, 222, 354, 354], 6544985/10^8, 192556203/10^8⟩
theorem cell11506_ok : cell11506.linearCheck = true ∨ cell11506.check = true :=
  Or.inl (by decide +kernel)

def cell11507 : QuadraticCell :=
  ⟨48, ![12, 12, 19, 26, 30], ![150, 150, 234, 318, 366], 6544985/10^8, 215519484/10^8⟩
theorem cell11507_ok : cell11507.linearCheck = true ∨ cell11507.check = true :=
  Or.inr (by decide +kernel)

def cell11508 : QuadraticCell :=
  ⟨48, ![12, 12, 19, 26, 31], ![150, 150, 234, 318, 378], 6544985/10^8, 202510079/10^8⟩
theorem cell11508_ok : cell11508.linearCheck = true ∨ cell11508.check = true :=
  Or.inl (by decide +kernel)

def cell11509 : QuadraticCell :=
  ⟨48, ![12, 12, 19, 27, 29], ![150, 150, 234, 330, 354], 6544985/10^8, 216720538/10^8⟩
theorem cell11509_ok : cell11509.linearCheck = true ∨ cell11509.check = true :=
  Or.inr (by decide +kernel)

def cell11510 : QuadraticCell :=
  ⟨48, ![12, 12, 19, 27, 30], ![150, 150, 234, 330, 366], 6544985/10^8, 203659212/10^8⟩
theorem cell11510_ok : cell11510.linearCheck = true ∨ cell11510.check = true :=
  Or.inl (by decide +kernel)

def cell11511 : QuadraticCell :=
  ⟨48, ![12, 12, 19, 27, 31], ![150, 150, 234, 330, 378], 6544985/10^8, 190617726/10^8⟩
theorem cell11511_ok : cell11511.linearCheck = true ∨ cell11511.check = true :=
  Or.inl (by decide +kernel)

def cell11512 : QuadraticCell :=
  ⟨48, ![12, 12, 19, 28, 28], ![150, 150, 234, 342, 342], 6544985/10^8, 217148549/10^8⟩
theorem cell11512_ok : cell11512.linearCheck = true ∨ cell11512.check = true :=
  Or.inr (by decide +kernel)

def cell11513 : QuadraticCell :=
  ⟨48, ![12, 12, 19, 28, 29], ![150, 150, 234, 342, 354], 6544985/10^8, 204321416/10^8⟩
theorem cell11513_ok : cell11513.linearCheck = true ∨ cell11513.check = true :=
  Or.inl (by decide +kernel)

def cell11514 : QuadraticCell :=
  ⟨48, ![12, 12, 19, 29, 29], ![150, 150, 234, 354, 354], 6544985/10^8, 191528574/10^8⟩
theorem cell11514_ok : cell11514.linearCheck = true ∨ cell11514.check = true :=
  Or.inl (by decide +kernel)

def cell11515 : QuadraticCell :=
  ⟨48, ![12, 12, 20, 26, 30], ![150, 150, 246, 318, 366], 6544985/10^8, 212891739/10^8⟩
theorem cell11515_ok : cell11515.linearCheck = true ∨ cell11515.check = true :=
  Or.inr (by decide +kernel)

def cell11516 : QuadraticCell :=
  ⟨48, ![12, 12, 20, 26, 31], ![150, 150, 246, 318, 378], 6544985/10^8, 199823030/10^8⟩
theorem cell11516_ok : cell11516.linearCheck = true ∨ cell11516.check = true :=
  Or.inl (by decide +kernel)

def cell11517 : QuadraticCell :=
  ⟨48, ![12, 12, 20, 27, 29], ![150, 150, 246, 330, 354], 6544985/10^8, 214387006/10^8⟩
theorem cell11517_ok : cell11517.linearCheck = true ∨ cell11517.check = true :=
  Or.inr (by decide +kernel)

def cell11518 : QuadraticCell :=
  ⟨48, ![12, 12, 20, 27, 30], ![150, 150, 246, 330, 366], 6544985/10^8, 201394242/10^8⟩
theorem cell11518_ok : cell11518.linearCheck = true ∨ cell11518.check = true :=
  Or.inl (by decide +kernel)

def cell11519 : QuadraticCell :=
  ⟨48, ![12, 12, 20, 27, 31], ![150, 150, 246, 330, 378], 6544985/10^8, 188314498/10^8⟩
theorem cell11519_ok : cell11519.linearCheck = true ∨ cell11519.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell11136, cell11137, cell11138, cell11139, cell11140, cell11141, cell11142, cell11143, cell11144, cell11145, cell11146, cell11147]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11136_ok
  · exact cell11137_ok
  · exact cell11138_ok
  · exact cell11139_ok
  · exact cell11140_ok
  · exact cell11141_ok
  · exact cell11142_ok
  · exact cell11143_ok
  · exact cell11144_ok
  · exact cell11145_ok
  · exact cell11146_ok
  · exact cell11147_ok

def part1 : List QuadraticCell := [cell11148, cell11149, cell11150, cell11151, cell11152, cell11153, cell11154, cell11155, cell11156, cell11157, cell11158, cell11159]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11148_ok
  · exact cell11149_ok
  · exact cell11150_ok
  · exact cell11151_ok
  · exact cell11152_ok
  · exact cell11153_ok
  · exact cell11154_ok
  · exact cell11155_ok
  · exact cell11156_ok
  · exact cell11157_ok
  · exact cell11158_ok
  · exact cell11159_ok

def part2 : List QuadraticCell := [cell11160, cell11161, cell11162, cell11163, cell11164, cell11165, cell11166, cell11167, cell11168, cell11169, cell11170, cell11171]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11160_ok
  · exact cell11161_ok
  · exact cell11162_ok
  · exact cell11163_ok
  · exact cell11164_ok
  · exact cell11165_ok
  · exact cell11166_ok
  · exact cell11167_ok
  · exact cell11168_ok
  · exact cell11169_ok
  · exact cell11170_ok
  · exact cell11171_ok

def part3 : List QuadraticCell := [cell11172, cell11173, cell11174, cell11175, cell11176, cell11177, cell11178, cell11179, cell11180, cell11181, cell11182, cell11183]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11172_ok
  · exact cell11173_ok
  · exact cell11174_ok
  · exact cell11175_ok
  · exact cell11176_ok
  · exact cell11177_ok
  · exact cell11178_ok
  · exact cell11179_ok
  · exact cell11180_ok
  · exact cell11181_ok
  · exact cell11182_ok
  · exact cell11183_ok

def part4 : List QuadraticCell := [cell11184, cell11185, cell11186, cell11187, cell11188, cell11189, cell11190, cell11191, cell11192, cell11193, cell11194, cell11195]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11184_ok
  · exact cell11185_ok
  · exact cell11186_ok
  · exact cell11187_ok
  · exact cell11188_ok
  · exact cell11189_ok
  · exact cell11190_ok
  · exact cell11191_ok
  · exact cell11192_ok
  · exact cell11193_ok
  · exact cell11194_ok
  · exact cell11195_ok

def part5 : List QuadraticCell := [cell11196, cell11197, cell11198, cell11199, cell11200, cell11201, cell11202, cell11203, cell11204, cell11205, cell11206, cell11207]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11196_ok
  · exact cell11197_ok
  · exact cell11198_ok
  · exact cell11199_ok
  · exact cell11200_ok
  · exact cell11201_ok
  · exact cell11202_ok
  · exact cell11203_ok
  · exact cell11204_ok
  · exact cell11205_ok
  · exact cell11206_ok
  · exact cell11207_ok

def part6 : List QuadraticCell := [cell11208, cell11209, cell11210, cell11211, cell11212, cell11213, cell11214, cell11215, cell11216, cell11217, cell11218, cell11219]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11208_ok
  · exact cell11209_ok
  · exact cell11210_ok
  · exact cell11211_ok
  · exact cell11212_ok
  · exact cell11213_ok
  · exact cell11214_ok
  · exact cell11215_ok
  · exact cell11216_ok
  · exact cell11217_ok
  · exact cell11218_ok
  · exact cell11219_ok

def part7 : List QuadraticCell := [cell11220, cell11221, cell11222, cell11223, cell11224, cell11225, cell11226, cell11227, cell11228, cell11229, cell11230, cell11231]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11220_ok
  · exact cell11221_ok
  · exact cell11222_ok
  · exact cell11223_ok
  · exact cell11224_ok
  · exact cell11225_ok
  · exact cell11226_ok
  · exact cell11227_ok
  · exact cell11228_ok
  · exact cell11229_ok
  · exact cell11230_ok
  · exact cell11231_ok

def part8 : List QuadraticCell := [cell11232, cell11233, cell11234, cell11235, cell11236, cell11237, cell11238, cell11239, cell11240, cell11241, cell11242, cell11243]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11232_ok
  · exact cell11233_ok
  · exact cell11234_ok
  · exact cell11235_ok
  · exact cell11236_ok
  · exact cell11237_ok
  · exact cell11238_ok
  · exact cell11239_ok
  · exact cell11240_ok
  · exact cell11241_ok
  · exact cell11242_ok
  · exact cell11243_ok

def part9 : List QuadraticCell := [cell11244, cell11245, cell11246, cell11247, cell11248, cell11249, cell11250, cell11251, cell11252, cell11253, cell11254, cell11255]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11244_ok
  · exact cell11245_ok
  · exact cell11246_ok
  · exact cell11247_ok
  · exact cell11248_ok
  · exact cell11249_ok
  · exact cell11250_ok
  · exact cell11251_ok
  · exact cell11252_ok
  · exact cell11253_ok
  · exact cell11254_ok
  · exact cell11255_ok

def part10 : List QuadraticCell := [cell11256, cell11257, cell11258, cell11259, cell11260, cell11261, cell11262, cell11263, cell11264, cell11265, cell11266, cell11267]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11256_ok
  · exact cell11257_ok
  · exact cell11258_ok
  · exact cell11259_ok
  · exact cell11260_ok
  · exact cell11261_ok
  · exact cell11262_ok
  · exact cell11263_ok
  · exact cell11264_ok
  · exact cell11265_ok
  · exact cell11266_ok
  · exact cell11267_ok

def part11 : List QuadraticCell := [cell11268, cell11269, cell11270, cell11271, cell11272, cell11273, cell11274, cell11275, cell11276, cell11277, cell11278, cell11279]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11268_ok
  · exact cell11269_ok
  · exact cell11270_ok
  · exact cell11271_ok
  · exact cell11272_ok
  · exact cell11273_ok
  · exact cell11274_ok
  · exact cell11275_ok
  · exact cell11276_ok
  · exact cell11277_ok
  · exact cell11278_ok
  · exact cell11279_ok

def part12 : List QuadraticCell := [cell11280, cell11281, cell11282, cell11283, cell11284, cell11285, cell11286, cell11287, cell11288, cell11289, cell11290, cell11291]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11280_ok
  · exact cell11281_ok
  · exact cell11282_ok
  · exact cell11283_ok
  · exact cell11284_ok
  · exact cell11285_ok
  · exact cell11286_ok
  · exact cell11287_ok
  · exact cell11288_ok
  · exact cell11289_ok
  · exact cell11290_ok
  · exact cell11291_ok

def part13 : List QuadraticCell := [cell11292, cell11293, cell11294, cell11295, cell11296, cell11297, cell11298, cell11299, cell11300, cell11301, cell11302, cell11303]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11292_ok
  · exact cell11293_ok
  · exact cell11294_ok
  · exact cell11295_ok
  · exact cell11296_ok
  · exact cell11297_ok
  · exact cell11298_ok
  · exact cell11299_ok
  · exact cell11300_ok
  · exact cell11301_ok
  · exact cell11302_ok
  · exact cell11303_ok

def part14 : List QuadraticCell := [cell11304, cell11305, cell11306, cell11307, cell11308, cell11309, cell11310, cell11311, cell11312, cell11313, cell11314, cell11315]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11304_ok
  · exact cell11305_ok
  · exact cell11306_ok
  · exact cell11307_ok
  · exact cell11308_ok
  · exact cell11309_ok
  · exact cell11310_ok
  · exact cell11311_ok
  · exact cell11312_ok
  · exact cell11313_ok
  · exact cell11314_ok
  · exact cell11315_ok

def part15 : List QuadraticCell := [cell11316, cell11317, cell11318, cell11319, cell11320, cell11321, cell11322, cell11323, cell11324, cell11325, cell11326, cell11327]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11316_ok
  · exact cell11317_ok
  · exact cell11318_ok
  · exact cell11319_ok
  · exact cell11320_ok
  · exact cell11321_ok
  · exact cell11322_ok
  · exact cell11323_ok
  · exact cell11324_ok
  · exact cell11325_ok
  · exact cell11326_ok
  · exact cell11327_ok

def part16 : List QuadraticCell := [cell11328, cell11329, cell11330, cell11331, cell11332, cell11333, cell11334, cell11335, cell11336, cell11337, cell11338, cell11339]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11328_ok
  · exact cell11329_ok
  · exact cell11330_ok
  · exact cell11331_ok
  · exact cell11332_ok
  · exact cell11333_ok
  · exact cell11334_ok
  · exact cell11335_ok
  · exact cell11336_ok
  · exact cell11337_ok
  · exact cell11338_ok
  · exact cell11339_ok

def part17 : List QuadraticCell := [cell11340, cell11341, cell11342, cell11343, cell11344, cell11345, cell11346, cell11347, cell11348, cell11349, cell11350, cell11351]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11340_ok
  · exact cell11341_ok
  · exact cell11342_ok
  · exact cell11343_ok
  · exact cell11344_ok
  · exact cell11345_ok
  · exact cell11346_ok
  · exact cell11347_ok
  · exact cell11348_ok
  · exact cell11349_ok
  · exact cell11350_ok
  · exact cell11351_ok

def part18 : List QuadraticCell := [cell11352, cell11353, cell11354, cell11355, cell11356, cell11357, cell11358, cell11359, cell11360, cell11361, cell11362, cell11363]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11352_ok
  · exact cell11353_ok
  · exact cell11354_ok
  · exact cell11355_ok
  · exact cell11356_ok
  · exact cell11357_ok
  · exact cell11358_ok
  · exact cell11359_ok
  · exact cell11360_ok
  · exact cell11361_ok
  · exact cell11362_ok
  · exact cell11363_ok

def part19 : List QuadraticCell := [cell11364, cell11365, cell11366, cell11367, cell11368, cell11369, cell11370, cell11371, cell11372, cell11373, cell11374, cell11375]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11364_ok
  · exact cell11365_ok
  · exact cell11366_ok
  · exact cell11367_ok
  · exact cell11368_ok
  · exact cell11369_ok
  · exact cell11370_ok
  · exact cell11371_ok
  · exact cell11372_ok
  · exact cell11373_ok
  · exact cell11374_ok
  · exact cell11375_ok

def part20 : List QuadraticCell := [cell11376, cell11377, cell11378, cell11379, cell11380, cell11381, cell11382, cell11383, cell11384, cell11385, cell11386, cell11387]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11376_ok
  · exact cell11377_ok
  · exact cell11378_ok
  · exact cell11379_ok
  · exact cell11380_ok
  · exact cell11381_ok
  · exact cell11382_ok
  · exact cell11383_ok
  · exact cell11384_ok
  · exact cell11385_ok
  · exact cell11386_ok
  · exact cell11387_ok

def part21 : List QuadraticCell := [cell11388, cell11389, cell11390, cell11391, cell11392, cell11393, cell11394, cell11395, cell11396, cell11397, cell11398, cell11399]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11388_ok
  · exact cell11389_ok
  · exact cell11390_ok
  · exact cell11391_ok
  · exact cell11392_ok
  · exact cell11393_ok
  · exact cell11394_ok
  · exact cell11395_ok
  · exact cell11396_ok
  · exact cell11397_ok
  · exact cell11398_ok
  · exact cell11399_ok

def part22 : List QuadraticCell := [cell11400, cell11401, cell11402, cell11403, cell11404, cell11405, cell11406, cell11407, cell11408, cell11409, cell11410, cell11411]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11400_ok
  · exact cell11401_ok
  · exact cell11402_ok
  · exact cell11403_ok
  · exact cell11404_ok
  · exact cell11405_ok
  · exact cell11406_ok
  · exact cell11407_ok
  · exact cell11408_ok
  · exact cell11409_ok
  · exact cell11410_ok
  · exact cell11411_ok

def part23 : List QuadraticCell := [cell11412, cell11413, cell11414, cell11415, cell11416, cell11417, cell11418, cell11419, cell11420, cell11421, cell11422, cell11423]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11412_ok
  · exact cell11413_ok
  · exact cell11414_ok
  · exact cell11415_ok
  · exact cell11416_ok
  · exact cell11417_ok
  · exact cell11418_ok
  · exact cell11419_ok
  · exact cell11420_ok
  · exact cell11421_ok
  · exact cell11422_ok
  · exact cell11423_ok

def part24 : List QuadraticCell := [cell11424, cell11425, cell11426, cell11427, cell11428, cell11429, cell11430, cell11431, cell11432, cell11433, cell11434, cell11435]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11424_ok
  · exact cell11425_ok
  · exact cell11426_ok
  · exact cell11427_ok
  · exact cell11428_ok
  · exact cell11429_ok
  · exact cell11430_ok
  · exact cell11431_ok
  · exact cell11432_ok
  · exact cell11433_ok
  · exact cell11434_ok
  · exact cell11435_ok

def part25 : List QuadraticCell := [cell11436, cell11437, cell11438, cell11439, cell11440, cell11441, cell11442, cell11443, cell11444, cell11445, cell11446, cell11447]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11436_ok
  · exact cell11437_ok
  · exact cell11438_ok
  · exact cell11439_ok
  · exact cell11440_ok
  · exact cell11441_ok
  · exact cell11442_ok
  · exact cell11443_ok
  · exact cell11444_ok
  · exact cell11445_ok
  · exact cell11446_ok
  · exact cell11447_ok

def part26 : List QuadraticCell := [cell11448, cell11449, cell11450, cell11451, cell11452, cell11453, cell11454, cell11455, cell11456, cell11457, cell11458, cell11459]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11448_ok
  · exact cell11449_ok
  · exact cell11450_ok
  · exact cell11451_ok
  · exact cell11452_ok
  · exact cell11453_ok
  · exact cell11454_ok
  · exact cell11455_ok
  · exact cell11456_ok
  · exact cell11457_ok
  · exact cell11458_ok
  · exact cell11459_ok

def part27 : List QuadraticCell := [cell11460, cell11461, cell11462, cell11463, cell11464, cell11465, cell11466, cell11467, cell11468, cell11469, cell11470, cell11471]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11460_ok
  · exact cell11461_ok
  · exact cell11462_ok
  · exact cell11463_ok
  · exact cell11464_ok
  · exact cell11465_ok
  · exact cell11466_ok
  · exact cell11467_ok
  · exact cell11468_ok
  · exact cell11469_ok
  · exact cell11470_ok
  · exact cell11471_ok

def part28 : List QuadraticCell := [cell11472, cell11473, cell11474, cell11475, cell11476, cell11477, cell11478, cell11479, cell11480, cell11481, cell11482, cell11483]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11472_ok
  · exact cell11473_ok
  · exact cell11474_ok
  · exact cell11475_ok
  · exact cell11476_ok
  · exact cell11477_ok
  · exact cell11478_ok
  · exact cell11479_ok
  · exact cell11480_ok
  · exact cell11481_ok
  · exact cell11482_ok
  · exact cell11483_ok

def part29 : List QuadraticCell := [cell11484, cell11485, cell11486, cell11487, cell11488, cell11489, cell11490, cell11491, cell11492, cell11493, cell11494, cell11495]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11484_ok
  · exact cell11485_ok
  · exact cell11486_ok
  · exact cell11487_ok
  · exact cell11488_ok
  · exact cell11489_ok
  · exact cell11490_ok
  · exact cell11491_ok
  · exact cell11492_ok
  · exact cell11493_ok
  · exact cell11494_ok
  · exact cell11495_ok

def part30 : List QuadraticCell := [cell11496, cell11497, cell11498, cell11499, cell11500, cell11501, cell11502, cell11503, cell11504, cell11505, cell11506, cell11507]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11496_ok
  · exact cell11497_ok
  · exact cell11498_ok
  · exact cell11499_ok
  · exact cell11500_ok
  · exact cell11501_ok
  · exact cell11502_ok
  · exact cell11503_ok
  · exact cell11504_ok
  · exact cell11505_ok
  · exact cell11506_ok
  · exact cell11507_ok

def part31 : List QuadraticCell := [cell11508, cell11509, cell11510, cell11511, cell11512, cell11513, cell11514, cell11515, cell11516, cell11517, cell11518, cell11519]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell11508_ok
  · exact cell11509_ok
  · exact cell11510_ok
  · exact cell11511_ok
  · exact cell11512_ok
  · exact cell11513_ok
  · exact cell11514_ok
  · exact cell11515_ok
  · exact cell11516_ok
  · exact cell11517_ok
  · exact cell11518_ok
  · exact cell11519_ok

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
end Profiles48_11136_11520
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_11136_11520.all_physical
