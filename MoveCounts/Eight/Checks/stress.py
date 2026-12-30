"""Finite stress of the reduced six families. Each exact cycle uses equal windows."""
from direct import classify7,solve,check
from itertools import product
from collections import Counter,defaultdict
import json

def tables(K):
    for a,c,b in product(range(1,K+1), repeat=3):
        core=[2,3,5,8,13*a-4]
        if a<b:
            for h,k in product([2,4],repeat=2):
                yield core+[10,13*c+h,13*b-k]
        yield core+[11,13*c+4,13*b+2]
        if c<b:yield core+[11,13*c+4,13*b+4]

def clock(S,cut):
    jumps=[]
    for s in S:
        r=s%13
        if r in (2,4,9,11):
            delta=r if r<=4 else r-13
            jumps.append(((s-delta)//13,delta//2))
    delay=max(d for d,_ in jumps)
    edges=[[(d,(j-k)) for d,k in jumps if 0<=j-k<4] for j in range(4)]
    rows=bytearray()
    seen={}
    for n in range(cut+delay):
        for col in edges:
            mask=0
            for d,j in col:
                if d<=n:mask|=1<<rows[4*(n-d)+j]
            rows.append((mask^(mask+1)).bit_length()-1)
        if n+1<delay:continue
        key=bytes(rows[-4*delay:])
        if key in seen:
            a=seen[key]
            return a,n+1-delay-a
        seen[key]=n+1-delay
    return None

def run(K=16,cut=1500):
    stats=defaultdict(Counter)
    examples={}
    totals=Counter()
    for S in tables(K):
        totals['generated']+=1
        label=classify7(S)
        res=clock(S,cut)
        if not res:
            totals['cutoff']+=1
            continue
        a,p=res
        M=max(S)
        if a==0 and 13*p>2*M+8:check(label,('filter',S,p))
        if not label:continue
        tab=stats[label]
        tab['accepted_completed']+=1
        if a:
            tab['transient']+=1
            continue
        tab['pure']+=1
        if 13*p<=2*M+8:continue
        tab['long']+=1
        if 13*p>3*M-1:tab['above_3M-1']+=1
        if label not in examples or examples[label]['p']*M<13*p*examples[label]['M']:
            r=solve(S,7,13*(cut+delay_bound(K)))
            check(r and not r['onset'] and r['p']==13*p,('cross',S))
            examples[label]=r
    return dict(K=K,limit=cut,stats=stats,totals=totals,largest_ratio_above_old_bound=examples)

def delay_bound(K):return K+1

if __name__=='__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))
