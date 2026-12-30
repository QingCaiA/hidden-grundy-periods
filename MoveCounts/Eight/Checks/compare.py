"""Compare two independently rebuilt archives. Run after Lean/verify.py."""
import argparse,json,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent.parent
def check(ok,msg):
    if not ok:raise ValueError(msg)
def sha(file):return hashlib.sha256(file.read_bytes()).hexdigest()
def compare(A,B):
    a,b=(json.loads((d/'run.json').read_text(encoding='utf8')) for d in [A,B])
    for row in [a,b]:
        check(row['status']=='PASS','unfinished')
        check(all(c['exit']==c['stderr_bytes']==0 for c in row['commands']),'command')
        check([c['name'] for c in row['commands']]==['version']+row['order']+['audit','replay','fresh'],'missing step')
        check(set(row['objects'])==set(row['order']),'missing olean')
        check(set(row['axioms'])<={'propext','Classical.choice','Quot.sound'},'axioms')
    for key in ['inputs','external','order','lean_sha256','checker_sha256','objects','summary','public','private','axioms']:
        check(a[key]==b[key],key)
    for src,h in a['inputs'].items():check(sha(root/'Lean'/src)==h,src)
    artifacts={}
    for nm in ['audit.txt','inventory.tsv','replay.txt','version.txt','fresh.txt','edges.tsv']:
        check(sha(A/nm)==sha(B/nm),nm)
        artifacts[nm]=sha(A/nm)
    return dict(status='PASS',inputs=len(a['inputs']),objects=len(a['objects']),
        commands=sum(len(v['commands']) for v in [a,b]),summary=a['summary'],identical=artifacts)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('A',nargs='?',type=Path,default=root/'Evidence'/'A')
    p.add_argument('B',nargs='?',type=Path,default=root/'Evidence'/'B')
    opts=p.parse_args()
    print(json.dumps(compare(opts.A,opts.B),indent=2))
