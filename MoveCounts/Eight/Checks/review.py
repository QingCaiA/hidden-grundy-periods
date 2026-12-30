"""Independent coverage and dependency checks by field, separate from verify.py."""
import sys,json,hashlib,csv
from collections import defaultdict,Counter
from pathlib import Path
from direct import check
root=Path(__file__).resolve().parents[1]
def sha(data):return hashlib.sha256(data).hexdigest()
def read(file):return json.loads(file.read_bytes())
def audit(folder):
    r=read(folder/'run.json')
    check(r['status']=='PASS' and len(r['commands'])==40,'incomplete')
    for t in r['commands']:
        check(not t['exit'] and not t['stderr_bytes'],t['name'])
        if t['name'] in r['order']:check(t['stdout_bytes']==0,t['name'])
    for f,h in r['inputs'].items():
        check(sha((root/'Lean'/f).read_bytes())==h,f)
    table=list(csv.DictReader((folder/'inventory.tsv').read_text('utf8').splitlines(),delimiter='\t'))
    mods=Counter(t['module'] for t in table)
    check(len(mods)==36 and set(mods)==set(r['order']),mods)
    names={t['name']:t for t in table}
    check(len(names)==len(table)==1374,'duplicate')
    rows=(folder/'replay.txt').read_text('utf8').splitlines()
    records={};pairs=set();edges=set();sizes={}
    for s in rows:
        tag,*cols=s.split('\t')
        if tag=='MODULE':
            m,k=cols
            check(m not in sizes,m)
            sizes[m]=int(k)
        elif tag=='AX':
            m,n,k,ax=cols
            check(n not in records and n in names and ax.startswith('#[') and ax.endswith(']'),n)
            deps={a.strip() for a in ax[2:-1].split(',') if a.strip()}
            t=names[n]
            check((t['kind'],t['module'],t['replay'])==(k,m,'primary'),n)
            check(deps==set(filter(None,t['axioms'].split(','))) and deps<=set(r['axioms']),n)
            records[n]=deps
        elif tag=='REPLAY':
            m,n=cols
            check((m,n) not in pairs and names[n]['module']==m,n)
            pairs.add((m,n))
        elif tag=='EDGE':
            n,u=cols
            check(n in names and u in names and (n,u) not in edges,s)
            edges.add((n,u))
        elif tag in ('RECHECK','COMPANION'):raise ValueError(s)
    check(sizes==mods and len(records)==len(pairs)==len(names),'coverage')
    check(names['PureGame.Rigidity.exception']['kind']=='definition' and
        not records['PureGame.Rigidity.exception'],'legal definition')
    listed=[tuple(row.split('\t')) for row in (folder/'edges.tsv').read_text('utf8').splitlines()[1:]]
    check(sorted(edges)==listed,'edges')
    graph=defaultdict(set)
    for n,u in edges:
        check(records[u]<=records[n],(n,u))
        graph[n].add(u)
    def closure(n):
        found=set()
        queue=[n]
        while queue:
            k=queue.pop()
            if k not in found:
                found.add(k)
                queue.extend(graph[k]-found)
        return found
    targets=['Oct.noFour','Oct.family','Oct.reduce','Oct.fourSharp','Oct.Grid.full','Oct.SeedLift.forced','Oct.lead','Oct.common','Oct.earlyLeft']
    report={}
    for name in targets:
        covered=closure(name)
        check(names[name]['sourceTheorem']=='public',name)
        report[name]=dict(count=len(covered),direct=sorted(graph[name]),axioms=sorted(records[name]))
    check({'Oct.fourSharp','Oct.lead','Oct.common','Oct.earlyLeft','Oct.Grid.multiple','Oct.SeedLift.forced','Delay.slower'} <= closure('Oct.family'),'family')
    check({'Seven.many4','Oct.Grid.lock','Oct.Grid.full','Oct.SeedLift.strip','Oct.Grid.aligned'} <= closure('Oct.fourSharp'),'four')
    check({'PureGame.Positive','PureGame.Pure','PureGame.Least','PureGame.IsSG','Delay.Hides'} <= closure('Oct.noFour'),'quantifiers')
    return dict(modules=len(mods),declarations=len(names),edges=len(edges),roots=report,
                kind=Counter(t['kind'] for t in table),new_public=sum(t['name'].startswith('Oct.') and t['sourceTheorem']=='public' for t in table))
if __name__=='__main__':
    d=Path(sys.argv[1]) if len(sys.argv)>1 else root/'Evidence/A'
    print(json.dumps(audit(d),indent=2,sort_keys=True))

