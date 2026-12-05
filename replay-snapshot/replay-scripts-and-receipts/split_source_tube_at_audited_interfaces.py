"""Isolate the Fourier coordinate layer from the native phase-chart proof."""
from pathlib import Path

base = Path(__file__).resolve().parent/'sc175-upper-four-source-joint/MUB6Joint/Mixed'
coordinates = base/'FourierCoordinates.lean'
source_tube = base/'SourceTube.lean'
coords, tube = (p.read_text() for p in (coordinates,source_tube))
assert 'import MUB6Joint.Mixed.FourierGroup00Bounds' in tube
assert coords.count('private theorem offset_eq') == 1
assert coords.count('theorem checked_near') == 1

def chunk(text, a, b):
    return text[text.index(a):text.index(b)]

def source_body(imports, original, section, footer, path):
    head = original[original.index('set_option autoImplicit false'):original.index('private abbrev ix')]
    text = ''.join('import '+name+'\n' for name in imports)+'\n'+head+section.rstrip()+'\n\n'+footer
    path.write_text(text)

orig_imports = ['MUB6Joint.FourierEnclosureGeometry',
                'QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedReuse',
                'Lean.Util.CollectAxioms']
end = 'end MUB6Joint.MixedFourier\n'
definitions = chunk(coords,'private abbrev ix','private theorem offset_eq').lstrip()
definition_lines = [
    ('noncomputable def center','/-- The released rational phase center in the original six-dimensional matrix indices. -/'),
    ('noncomputable def dirs','/-- The released four real tangent directions in original matrix indices. -/'),
]
for sig,doc in definition_lines:
    definitions = definitions.replace(sig,doc+'\n'+sig,1)
definition_lines = definitions.replace('private abbrev ix', 'abbrev ix')
fixed = chunk(coords,'/-- A phase matrix already satisfying','\n#print axioms').lstrip()
source_body(orig_imports[:2],coords,definition_lines+fixed,end,base/'FourierCoordinatesData.lean')

norms = chunk(coords,'private theorem offset_eq','/-- A phase matrix in the released affine enclosure')
docstrings = {
    'offset_eq': 'The checked affine offset agrees with the native Fourier phase and winding.',
    'centered_coe': 'The horizontal projections agree after reindexing the six coordinates.',
}
for name,doc in docstrings.items():
    norms=norms.replace(f'private theorem {name}',f'/-- {doc} -/\ntheorem {name}',1)
for name in ('margin','tang_bound'):
    norms=norms.replace(f'private theorem {name}',f'theorem {name}',1)
audit = '''#print axioms margin
#print axioms tang_bound
run_cmd do
  for decl in [``offset_eq, ``centered_coe, ``margin, ``tang_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
'''
source_body(['MUB6Joint.Mixed.FourierCoordinatesData','Lean.Util.CollectAxioms'],
            coords,norms,audit+end,base/'FourierNorms.lean')

remaining = chunk(coords,'/-- A phase matrix in the released affine enclosure','/-- A phase matrix already satisfying')
source_body(['MUB6Joint.Mixed.FourierNorms','Lean.Util.CollectAxioms'],
            coords,remaining,coords[coords.index('#print axioms checked_near'):],coordinates)

footer = 'end MUB6Joint.MixedFourier.SourceTube\n'
geom = chunk(tube,'/-- Horizontal projection commutes','private noncomputable def fourierDir')
geom += chunk(tube,'private theorem hor_scale','private theorem center_fit')
geom += chunk(tube,'private theorem hor_diff','/-- The input phase has a representative')
for name in ('reorder_hor','reorder_norm','raw_bound','hor_scale','hor_sum','norm_sum','hor_diff'):
    geom=geom.replace(f'private theorem {name}',f'theorem {name}',1)
geom=geom.replace('private noncomputable def delta0','noncomputable def delta0',1)
source_body(['MUB6Joint.Mixed.FourierCoordinatesData',
             'QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core'],tube,geom,footer,
            base/'SourceTubeHorizontal.lean')

linear = chunk(tube,'private noncomputable def fourierDir','private theorem hor_scale')
linear += chunk(tube,'private theorem center_fit','private theorem hor_diff')
linear = linear.replace('private noncomputable def fourierDir','noncomputable def fourierDir',1)
for name in ('linear_at','residual_at','center_fit','slope_fit','all_slopes'):
    linear=linear.replace(f'private theorem {name}',f'theorem {name}',1)
source_body(['NoFourMUBs.X.Frame','MUB6Joint.Mixed.FourierNorms',
             'MUB6Joint.Mixed.SourceTubeHorizontal'],tube,linear,footer,base/'SourceTubeLinear.lean')

root = tube[tube.index('/-- The input phase has a representative'):tube.index('#print axioms fitted')]
source_body(['MUB6Joint.Mixed.SourceTubeLinear','Lean.Util.CollectAxioms'],tube,root,
            tube[tube.index('#print axioms fitted'):],source_tube)
print('Split finite readout, horizontal transport, scalar bounds and the physical placement theorem.')
