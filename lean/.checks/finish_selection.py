from pathlib import Path
import re,hashlib,sys
sys.path.insert(0,'.')
from scripts.check_audit import check_sources
d=Path('LiebMasterReductionLean')
l=Path('.checks/NewTargetCheck.current.log').read_text()
assert 'Build completed successfully' in l and not re.search('^(warning:|error:)',l,re.M)
names=Path('.checks/selected_names.txt').read_text().splitlines()
reports=re.findall(r"^info: LiebMasterReductionLean/NewTargetCheck.lean:\d+:\d+: '([^']+)' depends on axioms: \[([^\]]+)\]$",l,re.M)
assert [i[0] for i in reports]==names
assert all(set(i[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'} for i in reports)
print(len(names),'verified selected axiom reports',set(v for _,v in reports))
p=d/'NewTargetCheck.lean'
if p.exists(): p.replace('.checks/new_target_check.txt')
r=d.with_suffix('.lean')
a=Path('Audit.lean')
for file,lines in [(r,Path('.checks/selected_imports.txt').read_text().splitlines()),(a,['#print axioms '+n for n in names])]:
 old=file.read_text()
 add=[v for v in lines if v not in old.splitlines()]
 print(file,'appended',len(add))
 if add:file.write_text(old.rstrip()+'\n'+'\n'.join(add)+'\n')
check_sources()
m=sorted(d.rglob('*.lean'))
print('library files',len(m),'lines',sum(x.read_bytes().count(b'\n') for x in m))
print('root lines',r.read_bytes().count(b'\n'),'audit lines',a.read_bytes().count(b'\n'))
print('imports',len(re.findall('^public import ',r.read_text(),re.M)))
targets=re.findall('^#print axioms (.*)',a.read_text(),re.M)
assert len(targets)==len(set(targets))
print('scheduled axiom targets',len(targets))
digest=hashlib.sha256((d/'SpecGate.lean').read_bytes()).hexdigest()
print('SpecGate SHA-256',digest)
assert digest=='ac02b03b04e376789b2ed50fa6a23c1fa97250656a7a7603209494c4249638cc'
