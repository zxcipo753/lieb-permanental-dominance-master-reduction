import json, re
from pathlib import Path
from collections import Counter
p = Path('lieb_master_reduction_export.ndjson')
ids = {0:''}
decls = {}
def record(kind, data):
    name=ids[data['name']]
    assert name not in decls, name
    decls[name]=kind
with p.open('rb') as f:
    print(json.loads(next(f)),flush=True)
    for line in f:
        if line.startswith(b'{"in":'):
            o=json.loads(line)
            n=o.get('str',o.get('num'))
            parent=ids[n['pre']]
            ids[o['in']]=(parent+'.' if parent else '')+str(n.get('str',n.get('i')))
        elif line.startswith((b'{"def":',b'{"thm":',b'{"opaque":',b'{"axiom":',b'{"quot":',b'{"inductive":')):
            (kind, data),=json.loads(line).items()
            if kind=='inductive':
                for k in ('types','ctors','recs'):
                    for val in data[k]: record(k,val)
            else: record(kind,data)
print('Exported declarations',len(decls),Counter(decls.values()))
roots = set(Path('selected.txt').read_text().splitlines())
audit = {l[1:].split("' ",1)[0]:l for l in Path('axioms_report.txt').read_text().splitlines()}
print('Missing roots', len(roots-decls.keys()),sorted(roots-decls.keys())[:10])
print('Missing audit targets',len(audit.keys()-decls.keys()),sorted(audit.keys()-decls.keys())[:10])
assert len(Path('selected.txt').read_text().splitlines())==18203 and roots<=decls.keys()
assert len(audit)==3843 and audit.keys()<=roots
print('All',len(roots),'selected declarations and all',len(audit),'audit targets present.')
assert {n for n,k in decls.items() if k=='axiom'}=={'propext','Classical.choice','Quot.sound'}
spec=Path('../../LiebMasterReductionLean/SpecGate.lean').read_text()
gates=re.findall(r'^theorem (\w+_spec)\b',spec,re.M)
assert len(gates)==spec.count(':= rfl')==7
names=gates+['quintic_fifth_norm','alternating_quartic','unsigned_two_pair','nested_cuts','necessity','Reduction.master_iff_joint','Reduction.joint_iff_prime','Reduction.master_iff_prime']
for target in names:
    name='Lieb.'+target
    assert decls[name]=='thm' and audit[name].endswith('depends on axioms: [propext, Classical.choice, Quot.sound]'),name
    print('Exported theorem',audit[name])
print('Coverage verified.')
