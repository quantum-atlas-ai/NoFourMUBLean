"""Generate checked Laurent coefficient identities, using the exact circuit and balanced ordered merges."""
from pathlib import Path
import argparse
from check_seed0_full_radius_strictness import Laurent, ZERO, source_polynomial


def code(k):
    x,y,z,w=k
    return x+9*(y+9*(z+9*w))


def ordered(d):
    out=sorted(d.items(), key=lambda t:code(t[0]))
    assert len({code(k) for k,c in out})==len(out)
    return out


class Circuit:
    def __init__(self):
        self.lines=[]
        self.values={}
        self.rules=[]

    def literal(self,name,d):
        terms=ordered(d)
        blocks=[]
        lines=self.lines
        for i in range(0,len(terms),32):
            block=f'{name}Block{i//32}'
            rows=', '.join('((%d,%d,%d,%d),%d)'%(*k,c) for k,c in terms[i:i+32])
            lines.append(f'def {block} : Terms := [{rows}]')
            blocks.append(block)
        lines.append(f'def {name} : Terms := ['+', '.join(blocks)+'].flatten')
        self.values[name]=Laurent(d)

    def known(self,name,expr,proof,operation):
        self.lines.append(f'private theorem {name}_check : {expr} = {name} := by decide +kernel')
        self.lines.append(f'private theorem {name}_eval (χ : Character) : eval χ {name} = {operation} := by')
        self.lines.extend('  '+line for line in proof)
        self.lines.append('')
        return name

    def multiply(self,name,a,b):
        p,q=self.values[a],self.values[b]
        if len(p)*len(q)>1700 and len(p)>1:
            rows=ordered(p)
            mid=len(rows)//2
            u,v,m,n=(name+suffix for suffix in ('Left','Right','First','Second'))
            self.literal(u,Laurent(rows[:mid]));self.literal(v,Laurent(rows[mid:]))
            self.multiply(m,u,b);self.multiply(n,v,b)
            self.literal(name,p*q)
            self.lines.append(f'private theorem {name}_split : {a} = {u} ++ {v} := by decide +kernel')
            return self.known(name,f'Merge.plus {m} {n}',[
                f'rw [← {name}_check,Merge.plus_eval,{m}_eval,{n}_eval,{name}_split,append_value,add_mul]'],
                f'eval χ {a} * eval χ {b}')
        self.literal(name,p*q)
        return self.known(name,f'Merge.times {a} {b}',[f'rw [← {name}_check,Merge.times_eval]'],f'eval χ {a} * eval χ {b}')

    def node(self,name,op,a,b=None):
        p=self.values[a]
        q=self.values[b] if b is not None else None
        self.rules.append(name+'_eval')
        if op=='times':return self.multiply(name,a,b)
        if op=='plus':out,expr,rewrite,sem=p+q,f'Merge.plus {a} {b}','Merge.plus_eval',f'eval χ {a} + eval χ {b}'
        elif op=='minus':out,expr,rewrite,sem=p-q,f'Merge.plus {a} (neg {b})','Merge.plus_eval,neg_eval,← sub_eq_add_neg',f'eval χ {a} - eval χ {b}'
        elif op=='neg':out,expr,rewrite,sem=-p,f'neg {a}','neg_eval',f'-eval χ {a}'
        elif op=='star':out,expr,rewrite,sem=p.adj(),f'Merge.conjugate {a}','Merge.conjugate_eval',f'star (eval χ {a})'
        else:raise ValueError(op)
        self.literal(name,out)
        return self.known(name,expr,[f'rw [← {name}_check,{rewrite}]'],sem)


def emit():
    c=Circuit();t=c.node
    c.lines.extend(['module','','public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentDiscriminant',
        'public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentMerge','import Lean.Util.CollectAxioms','',
        '/-! Coefficients of the original strict discriminant, checked by separate exact convolution identities.',
        'oq_supports: mub6','-/','@[expose] public section','set_option autoImplicit false','set_option warningAsError true',
        'set_option maxRecDepth 150000','set_option maxHeartbeats 0','namespace QatlibOpenQuestions.MUB6.SeedAtlas.Laurent.Table','',
        'private theorem append_value (χ : Character) (p q : Terms) : eval χ (p++q) = eval χ p+eval χ q := by simp [eval]',''])
    for k in [1,3,4,9,15,18,27]:
        c.values[f'(constant {k})']=Laurent({ZERO:k})
    a,b,d,e=[f'(variableTerm {i})' for i in range(4)]
    for i,s in enumerate((a,b,d,e)): c.values[s]=Laurent({tuple(int(i==j) for j in range(4)):1})
    n=lambda x:f'(constant {x})'
    s=t('s','neg',t('sSum','plus',t('sTwo','plus',n(1),a),b))
    v=t('v','neg',t('vSum','plus',t('vTwo','plus',n(1),d),e))
    f=t('f','neg',t('fSum','plus',t('fTwo','plus',n(1),t('da','times',d,t('ac','star',a))),t('eb','times',e,t('bc','star',b))))
    x=t('x','times',s,t('sc','star',s));y=t('y','times',v,t('vc','star',v));z=t('z','times',f,t('fc','star',f))
    q=t('q','plus',t('qTwo','plus',x,y),z)
    j0=t('jZero','times',t('sf','times',s,f),'vc')
    j=t('j','plus',j0,t('jc','star',j0))
    g=t('g','plus',t('gSub','minus',n(27),t('threeQ','times',n(3),q)),j)
    eta=t('eta','plus',t('etaSub','minus',n(9),q),j)
    xy=t('xy','times',x,y)
    chi=t('chi','plus',t('chiSub','minus',t('chiSubA','minus',t('chiAdd','plus',t('chiAddA','plus',xy,t('xz','times',x,z)),t('yz','times',y,z)),t('xyz','times',xy,z)),t('qPair','times',t('qNine','minus',q,n(9)),t('qEighteen','minus',q,n(18)))),t('qj','times',t('qFifteen','minus',q,n(15)),j))
    full=t('all','minus',t('gTerm','times',t('gSquare','times',t('gScale','times',n(4),g),g),eta),t('chiSquare','times',chi,chi))
    tab=c.values[full]
    assert len(tab)==2083 and tab.adj()==tab and tab==source_polynomial()
    pos=Laurent((k,v) for k,v in tab.items() if k>tuple(-i for i in k))
    assert len(pos)==1041
    c.literal('positive',pos)
    dc=tab[ZERO]
    c.lines += [f'def dc : ℤ := {dc}','',
        'private theorem source_value (χ : Character) : eval χ discriminant = eval χ all := by',
        '  simp only [discriminant,sqNorm,minus_eval,plus_eval,mul_eval,neg_eval,conj_eval,'+', '.join(c.rules)+']','',
        'private theorem paired : Merge.plus (Merge.plus (constant dc) positive) (Merge.conjugate positive) = all := by decide +kernel','',
        '/-- Every radian input evaluates to the constant and the paired real Fourier modes. -/',
        'theorem real_modes (x : Fin 4 → ℝ) :',
        '    Affine.strictR (fun i => Complex.exp ((x i:ℂ)*Complex.I)) = (dc:ℝ) + 2*(eval (radian x) positive).re := by',
        '  have eqn := congrArg Complex.re (expansion x).symm',
        '  rw [source_value,← paired,Merge.plus_eval,Merge.plus_eval,constant_eval,Merge.conjugate_eval] at eqn',
        '  simp at eqn','  linarith','',
        '#print axioms real_modes','run_cmd do','  for ax in ← Lean.collectAxioms ``real_modes do',
        '    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
        'end QatlibOpenQuestions.MUB6.SeedAtlas.Laurent.Table','']
    return '\n'.join(c.lines)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('target',type=Path)
    args=p.parse_args();args.target.write_text(emit())
