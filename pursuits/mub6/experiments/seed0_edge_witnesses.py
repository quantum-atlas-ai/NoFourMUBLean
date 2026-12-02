"""Export exact continuous O/U statements for a contiguous section of the seed-0 label pairs."""

import argparse
from pathlib import Path

from check_seed0_first_order_pair import inputs
from seed0_support_graph import label_coordinates, pair_witness, rejected


def label_module(labels):
    lines = ['module','','public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCLabelPair',
             '', '/-! Original seed-0 midpoints and exact cycle radii.', 'oq_supports: mub6','-/',
             '@[expose] public section','namespace QatlibOpenQuestions.MUB6.Seed0Support','',
             'def rawLabels : Array (Array (ℕ × ℕ × ℕ)) := #[']
    for i in range(0,len(labels),8):
        rows = ', '.join(f'({u},{n},{d})' for u,n,d,_ in labels[i:i+8])
        lines.append('  #['+rows+']'+(',' if i+8<len(labels) else ''))
    lines += [']','', 'def label (a : Fin 741) : StageCSupport.PhaseLabel :=',
              '  let l := ((rawLabels.getD (a.val/8) #[]).getD (a.val%8) (0,0,1))',
              '  ⟨l.1, (l.2.1 : ℚ)/l.2.2⟩', '', 'end QatlibOpenQuestions.MUB6.Seed0Support','']
    return '\n'.join(lines)


def window(seed, phases, start, stop):
    if not 0 <= start < stop <= len(seed['labels']):
        raise ValueError('invalid first-label range')
    radii,digits = label_coordinates(seed)
    entries = []
    counts = [0,0,0,0]
    for a in range(start,stop):
        for b in range(a):
            numbers = pair_witness(a,b,radii,digits,phases)
            entries.append((a,b,*numbers))
            o1,o2,u1,u2 = rejected(numbers)
            for i,val in enumerate((o1,(not o1) and o2,u1,(not u1) and u2)):
                counts[i] += val
    lines = ['module','','public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0EdgeTransport',
             'import Lean.Util.CollectAxioms','','/-! Actual seed-0 graph comparisons on a specified range.',
             'oq_supports: mub6','-/','@[expose] public section','set_option autoImplicit false','set_option warningAsError true',
             'namespace QatlibOpenQuestions.MUB6.Seed0Support',f'namespace From{start}To{stop}', '']
    pieces = []
    for i in range(0,len(entries),8):
        name = f'part{i//8}';pieces.append(name)
        rows = ', '.join('⟨'+','.join(map(str,v))+'⟩' for v in entries[i:i+8])
        lines += [f'def {name} : List PairEntry := [{rows}]',
                  f'theorem {name}_checks : {name}.all PairEntry.check = true := by decide +kernel','']
    lines += ['def pieces : List (List PairEntry) := ['+', '.join(pieces)+']',
              'theorem all_checked : pieces.flatten.all PairEntry.check = true := by',
              '  simp ['+', '.join(['pieces', *[n+'_checks' for n in pieces]])+']',
              'set_option maxRecDepth 10000 in',
              f'theorem count : pieces.flatten.length = {len(entries)} := by decide +kernel',
              'theorem all_physical (e : PairEntry) (member : e ∈ pieces.flatten) : e.Physical :=',
              '  e.sound (List.all_eq_true.mp all_checked _ member)',
              '#print axioms all_physical',
              'run_cmd', '  for ax in (← Lean.collectAxioms ``all_physical) do',
              '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do',
              '      throwError "unexpected axiom in the physical edge window: {ax}"',
              f'end From{start}To{stop}','end QatlibOpenQuestions.MUB6.Seed0Support','']
    return '\n'.join(lines), counts


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('labels',type=Path)
    p.add_argument('window',type=Path)
    p.add_argument('--start',type=int,required=True)
    p.add_argument('--stop',type=int,required=True)
    a=p.parse_args()
    seed,phases=inputs()
    a.labels.write_text(label_module(seed['labels']))
    contents,counts=window(seed,phases,a.start,a.stop)
    a.window.write_text(contents)
    print('O direct / extra support, U direct / extra support:', counts)
