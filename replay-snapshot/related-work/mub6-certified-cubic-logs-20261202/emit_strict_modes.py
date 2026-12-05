from pathlib import Path
import sys
from check_seed0_full_radius_strictness import source_polynomial

def encode(a):
    x,y,z,w=a
    return x+9*(y+9*(z+9*w))

def terms(name,array):
    blocks=[]
    for j in range(0,len(array),40):
        block=name+'Block'+str(j//40)
        rows=', '.join('((%d,%d,%d,%d),%d)'%(*key,coefficient) for key,coefficient in array[j:j+40])
        blocks.extend([f'def {block} : Terms := [{rows}]'])
    names=[name+'Block'+str(j//40) for j in range(0,len(array),40)]
    return [*blocks, f'def {name} : Terms := ['+', '.join(names)+'].flatten', '']

def source():
    tab=source_polynomial()
    full=sorted(tab.items(),key=lambda t:encode(t[0]))
    assert len(set(encode(key) for key,_ in full))==len(full)
    pos=[(n,c) for n,c in sorted(tab.items()) if n>tuple(-x for x in n)]
    return '\n'.join([
        'module','','public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentDiscriminant',
        'import Lean.Util.CollectAxioms','','/-! The 2,083 Laurent coefficients of the source circuit and their positive-frequency pairs.',
        'oq_supports: mub6','-/','@[expose] public section','set_option autoImplicit false','set_option warningAsError true',
        'set_option maxRecDepth 150000','set_option maxHeartbeats 0','namespace QatlibOpenQuestions.MUB6.SeedAtlas.Laurent.Table','',
        *terms('all',full),*terms('positive',pos),
        f'def dc : ℤ := {tab[(0,0,0,0)]}',
        'private theorem polynomial : discriminant = all := by decide +kernel',
        'private theorem pairs : compact (constant dc ++ positive ++ conj positive) = all := by decide +kernel','',
        '/-- The source discriminant on every radian input equals one constant and the paired Fourier contributions. -/',
        'theorem real_modes (x : Fin 4 → ℝ) :',
        '    Affine.strictR (fun i => Complex.exp ((x i:ℂ)*Complex.I)) = (dc:ℝ) + 2*(eval (radian x) positive).re := by',
        '  have eqn := congrArg Complex.re (expansion x).symm',
        '  rw [polynomial,← pairs,compact_eval] at eqn',
        '  have app (p q : Terms) : eval (radian x) (p++q) = eval (radian x) p + eval (radian x) q := by simp [eval]',
        '  rw [app,app,constant_eval,conj_eval] at eqn',
        '  simp at eqn','  linarith','','#print axioms real_modes','run_cmd do',
        '  for ax in ← Lean.collectAxioms ``real_modes do',
        '    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
        'end QatlibOpenQuestions.MUB6.SeedAtlas.Laurent.Table','',
    ])
if __name__=='__main__':
    Path(sys.argv[1]).write_text(source())
