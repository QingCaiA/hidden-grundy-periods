"""Optional discovery procedure for the 21-row, height-five certificate.
Only the two nonconstant columns are searched. No output of this file
enters Lean. The full thirteen-column verification uses weaker hypotheses.
"""
import argparse
import hashlib
import itertools
import json
import subprocess
import tempfile
from pathlib import Path
from check import FAMILIES,table,require

def formula(n):
    # States 0,1,2 denote a loss, the next heap, and any other win.
    # The discovery model presumes 1,2 in T. Histories are newest first.
    histories=[(0,), (1,0), (2,1,0), (2,2,1), (2,2,2), (0,2,1), (0,2,2), (1,0,2)]
    names={}
    clauses=[]
    def var(*key):
        if key not in names:names[key]=len(names)+1
        return names[key]
    def add(*ls):clauses.append(' '.join(map(str,ls))+' 0')
    # A step 13*d+7*h, h=1 or -1, links opposite columns.
    delta=[(d,h) for d in range(1,n+1) for h in (-1,1) if d<n or h<0]
    short={z:var('f',z) for z in delta}
    long={z:var('g',z) for z in delta}
    repeat={z:var('u',z) for z in delta}
    add(short[1,-1])
    add(*repeat.values())
    for z in delta:
        add(-repeat[z],short[z])
        add(-repeat[z],long[z])
    # At least one win state must be different from the losing state.
    ds=[]
    for i in range(2*n):
        for x in (1,2):
            df=var('diff',i,x)
            ds.append(df)
            for c in range(3):add(-df,-var(0,i,c),-var(x,i,c))
    add(*ds)
    for i in range(2*n):
        r,j=divmod(i,2)
        for x in range(3):
            cell=[var(x,i,c) for c in range(3)]
            add(*cell)
            for a,b in itertools.combinations(cell,2):add(-a,-b)
            prior=[p for p in histories[:5] if p[0]==x]
            need=[[[],[]] for _ in prior]
            for z in delta:
                d,h=z
                if j-h not in (0,1):continue
                idx=(i-2*d-h)%(2*n)
                cross=int(d>r)
                # Equality is forbidden on every allowed pair of endpoints.
                for y in range(3):
                    for c in range(3):
                        for lag,flag in [(cross,short[z]),(cross+1,long[z])]:
                            if any(len(p)>lag and p[0]==x and p[lag]==y for p in histories):
                                add(-flag,-cell[c],-var(y,idx,c))
                        if (cross and (x!=y or x==2)) or (not cross and (x!=0 or y!=1)):
                            add(-repeat[z],-cell[c],-var(y,idx,c))
                # On a winning source heap there is a move to state 0.
                # Its successor is state 1, usable in the wrapped case.
                for u,p in enumerate(prior):
                    for lag,flag in [(cross,short[z]),(cross+1,long[z]),(-1,repeat[z])]:
                        if lag>=len(p) or (lag<0 and x==0):continue
                        y=p[lag] if lag>=0 else 1-cross
                        for c in range(2):
                            a=var('sup',flag,idx,y,c)
                            add(-a,flag)
                            add(-a,var(y,idx,c))
                            need[u][c].append(a)
            for row in need:
                for c in range(2):add(*cell[:c+1],*row[c])
    cnf=f'p cnf {len(names)} {len(clauses)}\n'+'\n'.join(clauses)+'\n'
    return cnf,names,(short,long,repeat)

def run(binpath,t):
    n=21
    cnf,names,flags=formula(n)
    exe=binpath.resolve(strict=True)
    version=subprocess.run([str(exe),'--version'],capture_output=True,text=True,check=True)
    require(not version.stderr,'version diagnostic')
    with tempfile.TemporaryDirectory(prefix='height-five-') as folder:
        f=Path(folder)/'search.cnf'
        f.write_text(cnf,encoding='ascii')
        p=subprocess.run([str(exe),'-q',str(f)],capture_output=True,text=True,timeout=t)
    require(p.returncode==10 and not p.stderr and 's SATISFIABLE' in p.stdout,
            ('no witness',p.returncode,p.stderr[:100]))
    ans={int(i) for line in p.stdout.splitlines() if line.startswith('v ') for i in line.split()[1:]}
    require(all(any(int(k) in ans for k in line.split()[:-1]) for line in cnf.splitlines()[1:]),'assignment')
    a,b,v=([13*d+7*h for (d,h),flag in family.items() if flag in ans] for family in flags)
    w=[''.join('245'[c] for i in range(2*n) for c in range(3) if names[x,i,c] in ans) for x in range(3)]
    fixed=sorted([2,5,8,11]+[k for k in a if k not in v]+[k+273 for k in b if k not in v])
    offset=[273-k for k in v]
    expected=FAMILIES['Sharp']
    full=table('Sharp')[0]
    actual=[''.join(str(r[i]) for i in range(273) if i%13 in (5,12)) for r in full]
    match=(fixed==expected[1] and offset==expected[2] and w==actual+[actual[1]])
    return dict(status='SAT',solver=version.stdout.strip(),exit=p.returncode,stderr_bytes=0,
        variables=len(names),cnf_sha256_lf=hashlib.sha256(cnf.encode()).hexdigest(),short=a,
        long_remainders=b,repeat=v,fixed=fixed,offsets=offset,rows=w,matches_Sharp=match)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('cadical',type=Path)
    ap.add_argument('--timeout',type=int,default=120)
    a=ap.parse_args()
    print(json.dumps(run(a.cadical,a.timeout),indent=2))
