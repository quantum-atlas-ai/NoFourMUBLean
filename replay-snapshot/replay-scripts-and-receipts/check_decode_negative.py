from pathlib import Path
import subprocess,sys
root=Path(sys.argv[1]);sys.path.insert(0,str(root/'pursuits/mub6/experiments'))
from export_sc175_hint_parts import released_words, REVISION
up=Path(sys.argv[2]);sys.path.insert(0,str(up/'kernel_atlas/generators'));from kpack import split_text
src=subprocess.check_output(['git','-C',str(up),'show',REVISION+':kernel_atlas/lean/KernelAtlas/X/SC175/H2Slab00.lean'],text=True)
decl,*_=released_words(src,0,3,split_text)
try:released_words(src.replace(decl,decl.replace('unpackL 62 12432','unpackL 62 2')),0,3,split_text)
except ValueError as ex:print('Truncated published stream rejected:',ex)
else:raise RuntimeError('truncated stream passed')
