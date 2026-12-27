"""One-coordinate changes to the R35 dynamic columns under coupled long-read equations.
Load local.py in this directory. The ten anchors, width and long offset are preserved.
"""
from local import encode,bits,solve,ports,A,Q,offset
from itertools import product
from collections import Counter

def test(ports,anchors=A,q=Q,offset=offset):
    st,inv,echo,rest,neg,poss,zero,carry,bit=ports
    assert neg+offset==bit and rest+offset==echo+q
    full=(1<<q)-1
    def rotate(n,d): return (n >> d)|(n<<(q-d)&full)
    dyn=encode(ports)
    a=encode(anchors)
    live=a|dyn
    states=[]
    for active,p,r,x,y in product(range(2),repeat=5):
        if (p and not r) or (not active and (not p or not r or x or y)):continue
        c=p or y
        now=a|encode(i for i,v in zip(ports,[p,not p,p,r,not x,x and not c,not x and not c,x and c,x!=c]) if v)
        prior=((1<<rest if not p else 0)|(1<<carry if y else 0)|a) if active else 0
        prior_max=prior|(live&~(1<<rest|1<<carry)) if active else 0
        far=(1<<neg if x else 0)|(1<<rest if not r else 0)
        far_max=far|(rotate(live,offset)&~(1<<neg|1<<rest))
        if now&far_max:return 'long'
        states.append((now,prior,prior_max,far))
    allowed=full^1
    for now,prior,prior_max,far in states:
        inp=(now<<q)|prior_max
        for d in bits(allowed):
            if now&(inp>>(q-d)):allowed&=~(1<<d)
    clauses=set()
    for now,prior,prior_max,far in states:
        inp=(now<<q)|prior
        hit=far
        for d in bits(allowed):hit|=inp>>(q-d)
        if hit&full!=full^now:return 'incomplete'
        for i in bits(full&~(now|far)):
            clauses.add(encode(d for d in bits(allowed) if (inp>>(q+i-d))&1))
    ans=solve(clauses,32)
    if ans: print('Found',ports,ans,flush=True)
    return 'compressed' if ans else 'fit'

if __name__=='__main__':
    assert test(ports)=='fit'
    for joint in ((0,),(1,),(2,3),(4,8),(5,),(6,),(7,)):
        counts=Counter()
        for d in range(-min(ports[i] for i in joint),Q-max(ports[i] for i in joint)):
            if not d:continue
            p=tuple(v+d if i in joint else v for i,v in enumerate(ports))
            if len(set(A+p))<len(A+p):continue
            counts[test(p)]+=1
        print('shift',tuple(ports[i] for i in joint),sum(counts.values()),sorted(counts.items()))

