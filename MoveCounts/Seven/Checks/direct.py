"""Independent mex, maximum-window verification and period minimization.
Only the ordinary zero-heap recurrence is used to generate the data.
Python 3.11+, standard library. Writes JSON to stdout.
"""
from itertools import combinations
from collections import Counter
import json,sys,hashlib

def require(c,e):
    if not c:raise ArithmeticError(e)

def run(moves,z):
    S=sorted(moves)
    M=S[-1]
    require(len(set(S))==len(S) and S[0]>0 and len(S)<=7,S)
    g=bytearray()
    seen={}
    for n in range(100*M+100):
        A={g[n-s] for s in S if s<=n}
        x=0
        while x in A:x+=1
        require((x==0)==(n%13 in (0,1,z)),(S,n,x))
        g.append(x)
        if len(g)>=M and len(g)%13==0:
            w=bytes(g[-M:])
            if w in seen:
                start=seen[w]
                dist=len(g)-M-start
                cycle=bytes(g[start:start+dist])
                p=(cycle+cycle).index(cycle,1)
                require(dist%p==0 and p%13==0,(S,p,dist))
                a=start
                while a>0 and g[a-1]==g[a+p-1]:a-=1
                require(g[a:len(g)-p]==g[a+p:] and len(g)>=a+p+M,(S,p,a))
                require(a==0 or g[a-1]!=g[a-1+p],(S,a))
                return dict(moves=S,M=M,period=p,onset=a,height=max(g),heaps=len(g),
                    witness=None if not a else [a-1,g[a-1],g[a-1+p]],
                    cycle_sha256=hashlib.sha256(g[a:a+p]).hexdigest(),
                    prefix=''.join(map(str,g[:min(130,len(g))])))
            seen[w]=len(g)-M
    raise ArithmeticError(('no verified cycle',S))

T=(2,3,5,8,10)
def predict(S):
    # Prediction is evaluated only after direct recursion, never inside it.
    nines=sorted(s for s in S if s%13==9)
    fours=[t for t in S if t%13==4]
    if not nines and not fours:return '13',13
    if not nines or 11 in S:return 'not-pure',None
    a=(nines[0]+4)//13
    fits=True
    for t in S:
        r=t%13
        if r in (2,11):
            b=(t+2)//13
            if b%(2*a):fits=False
        elif r in (4,9):
            b=(t+4)//13
            if (b+a)%(2*a):fits=False
        else:require(r in (3,5,8,10),S)
    if fits:return 'alternating',26*a
    if fours:return 'sum',nines[0]+fours[0]
    return 'not-pure',None

def verify(limit):
    stats={}; h=hashlib.sha256()
    total=games=0
    prefixes=[T,T+(9,),(2,3,5,8,11),(2,3,5,8,9,11),T+(11,),T+(9,11)]
    for z,Fset,R in [(7,prefixes,(2,3,4,5,8,9,10,11)), (4,[(2,5,6,8,11)],(2,5,6,7,8,11))]:
        pool=[13*i+r for i in range(1,limit+1) for r in R]
        for F in Fset:
            count=Counter()
            for k in range(8-len(F)):
                for extra in combinations(pool,k):
                    S=sorted(F+extra)
                    d=run(S,z)
                    games+=1
                    total+=d['heaps']
                    p=d['period']; a=d['onset']; M=d['M']
                    if z==7:
                        tag,pred=predict(S)
                        require((a==0 and p==pred) or (a!=0 and pred is None),d)
                        count[tag]+=1
                    else:
                        require(p<=max(13,M+6),d)
                        count['pure' if a==0 else 'not-pure']+=1
                    require(a!=0 or p<=max(13,2*M+8),d)
                    if p>max(13,2*M+8):count['also-exceeds-pure-bound']+=1
                    h.update((json.dumps(d,sort_keys=True)+'\n').encode())
            stats['Z'+str(z)+' '+' '.join(map(str,sorted(F)))]=dict(count)
    samples={}
    for name,S in [('seven-tight',T+(16,22)),('left-blocked',T+(9,11)),('eventual-only',T+(9,15)),
        ('two-nines',T+(22,74)),('left-aligned',T+(22,50)),('right-aligned',T+(22,54)),
        ('mixed-shorter',T+(22,82)),('mixed-equal',T+(22,30)),('mixed-sum',T+(22,43)),
        ('early-four',T+(87,17)),('far-right',T+(126,3642)),('far-mixed',T+(139,3761))]:
        d=run(S,7);tag,p=predict(S)
        require((d['onset']==0 and p==d['period']) or (p is None and d['onset']>0),d)
        samples[name]=dict(d,kind=tag)
    require(samples['eventual-only']['period']>2*samples['eventual-only']['M']+8,samples)
    for a in [2,3,4,10,31,109,503]:
        d=run(T+(16,13*a-4),7)
        require(d['period']==2*d['M']+8 and d['onset']==0,d)
    return dict(status='PASS',max_quotient=limit,enumerated=games,heaps=total,
        digest=h.hexdigest(),by_short_set=stats,samples=samples,
        equality_a=[2,3,4,10,31,109,503])
if __name__=='__main__':
    print(json.dumps(verify(int(sys.argv[1]) if len(sys.argv)>1 else 12),indent=2))
