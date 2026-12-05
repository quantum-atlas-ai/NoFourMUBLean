from continue_proofs_dec03 import t,build
p=t/'sc175-light-qa'
ns='KernelAtlas.X.SC175.Subslabs.Cell'
build('sc175-light-cells-replay-five',p,[ns+n for n in ['11_09','01_01','04_10','07_01','10_10']])
build('sc175-two-segmented-slab08',p,[ns+'00_08'])
build('sc175-two-segmented-slab00',p,[ns+'00_00'])
