import pathlib,re,sys
d=pathlib.Path('.checks/order5')
for name in sys.argv[1:]:
 p=d/'LiebSubgroup'/(name+'.lean')
 t=p.read_text().replace('import LiebSubgroup.', 'import LiebMasterReductionLean.FiveCase')
 t=t.replace('zero `sorry`, zero custom axioms','kernel-checked').replace('Zero `sorry`, zero custom axioms!', 'Kernel-checked.').replace('zero custom axioms, zero `sorry`','kernel-checked')
 t=re.sub(r'^import (.*)$', r'public import \1', t, flags=re.M)
 i=t.rindex('public import ')
 j=t.index('\n',i)
 t='module\n\n/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,\n   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/\n'+t[:j]+'\n\n@[expose] public section\n'+t[j:]
 pathlib.Path('LiebMasterReductionLean/FiveCase'+name+'.lean').write_text(t)
