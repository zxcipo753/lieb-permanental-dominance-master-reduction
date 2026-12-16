import json,pathlib,concurrent.futures,subprocess
d=json.load(open('tree.json'))
def fetch(p):
 dest=pathlib.Path(p.removeprefix('formal/Conjectures/').replace('.lean','.txt'))
 dest.parent.mkdir(exist_ok=True)
 if dest.exists():return
 subprocess.run(['curl','-sSLf','--max-time','30','--retry','2','-o',str(dest),'https://raw.githubusercontent.com/coracle-us/conjectures/'+d['sha']+'/'+p],check=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
 list(pool.map(fetch,[i['path'] for i in d['tree'] if i['path'].startswith('formal/Conjectures/LiebOrder') and i['path'].endswith('.lean')]))
