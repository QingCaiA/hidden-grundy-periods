"""Validate the delivered files, replay evidence and independently re-run mex."""
from pathlib import Path
import json,hashlib
from collections import Counter
import compare,direct

root=Path(__file__).resolve().parent.parent
def require(ok,detail):
    if not ok:raise RuntimeError(detail)
def sha(data):return hashlib.sha256(data).hexdigest()
def read(rel):return json.loads((root/rel).read_bytes())
def verify():
    files={}
    for line in (root/'SHA256SUMS.txt').read_text('utf-8').splitlines():
        h,rel=line.split('  ',1)
        p=(root/rel).resolve()
        require(rel not in files and root in p.parents and p.is_file(),rel)
        files[rel]=h
        require(sha(p.read_bytes())==h,rel)
    actual={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() and
            '__pycache__' not in p.parts and p.name!='SHA256SUMS.txt' and p.suffix!='.zip'}
    require(actual==set(files),actual.symmetric_difference(set(files)))
    r=compare.compare(root/'Evidence/A',root/'Evidence/B')
    require(r==read('Evidence/compare.json'),'build comparison')
    print('PASS',len(files),'files,',r['commands'],'commands,',r['objects'],'objects')
    sources=read('Evidence/sources.json')
    require(len(sources['matches'])==16,'prior sources')
    for f,h in sources['matches'].items():require(files['Lean/'+f]==h,f)
    prior=read('Evidence/direct.json')
    require(prior==direct.verify(prior['max_quotient']),'direct recurrence')
    print('PASS',prior['enumerated'],'move sets,',prior['heaps'],'heap values')
if __name__=='__main__':verify()
