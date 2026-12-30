"""Verify the unpacked bundle and rerun independent finite tests."""
from pathlib import Path
import json,hashlib
from review import audit
from compare import compare
from direct import check,run
import stress
root=Path(__file__).resolve().parents[1]
def read(s):return json.loads((root/s).read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
    h={}
    for line in (root/'SHA256SUMS.txt').read_text('utf8').splitlines():
        key,f=line.split('  ',1)
        p=(root/f).resolve()
        check(root in p.parents and f not in h and sha(p.read_bytes())==key,f)
        h[f]=key
    actual={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() and
            '__pycache__' not in p.parts and p.name!='SHA256SUMS.txt' and p.suffix!='.zip'}
    check(set(h)==actual,set(h)^actual)
    refs=read('Evidence/sources.json')
    check(len(refs['matches'])==29 and all(h['Lean/'+f]==v for f,v in refs['matches'].items()),'parents')
    seed=(root/'Lean/SeedLift.lean').read_bytes()
    orig=sha(seed.replace(b'would have a bounded',b'would admit a bounded'))
    check(orig==refs['collaboration']['original']==read('Evidence/Preflight/run.json')['inputs']['SeedLift.lean'],'preflight')
    check(sha(seed)==refs['collaboration']['final'],'collaboration')
    a,b=(root/'Evidence'/s for s in ('A','B'))
    r=compare(a,b)
    check(r==read('Evidence/compare.json'),'two runs')
    check(audit(a)==audit(b)==read('Evidence/review.json'),'coverage')
    print('PASS',len(h),'files,',r['objects'],'modules,',r['commands'],'commands')
    d=run()
    check(d==read('Evidence/direct.json'),'direct mex')
    e=stress.run()
    check(e==read('Evidence/stress.json'),'templates')
    print('PASS direct and reduced checks',sum(m['checked'] for m in d['exceptional'].values()),e['totals'])
if __name__=='__main__':main()
