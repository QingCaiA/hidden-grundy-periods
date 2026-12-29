"""Finite cross-check from positive moves, independent of Lean and the search.
All row strings below use the actual nimbers (no colour subtraction).
"""
import argparse, hashlib, itertools, json
from pathlib import Path

BASE=[1,2,6,7,8,9,15,23,28,33,37,42,50,51,63,71,73,75,79,82,87,104,110,117,118,119,130,133,137,141,169,186,191]
FAMILIES={
 'Sharp':(273,[2,5,6,8,11,45,46,72,111,201,267,279,345,396,462,474,540],[189,123],4,85,5,57,65),
 'Few': (91,[2,3,5,8,11,17,48,74,80],[50],7,43,7,90,0),
 'Solo':(143,[2,3,5,8,10,24,28,35,48,108,119,243],[100],7,46,6,47,4),
 'Low':(117,[2,3,5,8,10,15,22,35,95],[28,9],7,77,6,153,28),
 'Four':(104,[2,5,6,8,11,20,32,46,72,123,136,163,176],[59,19],4,81,6,90,26)
}
def require(ok,msg):
    if not ok:raise ValueError(msg)
def steps(key,T):
    b,f,d,*_=FAMILIES[key]
    s=f+[b*t-a for t in T for a in d]
    require(min(s)>0 and len(set(s))==len(s),('moves',key,T))
    return sorted(s)
def source(n):return BASE+[192*n-120]
def mex(S,stop):
    g=bytearray()
    for i in range(stop):
        seen=set()
        for s in S:
            if s>i:break
            seen.add(g[i-s])
        j=0
        while j in seen:j+=1
        g.append(j)
    return bytes(g)
def rotation(g):
    return (g+g).find(g,1)
def table(key):
    b,f,d,z,k,h,peak,u=FAMILIES[key]
    # The source {1} begins with a loss and a win.
    x=mex(steps(key,[1]),2*b)
    w=[x[:b],x[b:]]
    require(max(x)==h and x[peak]==h,key)
    require(all((v==0)==(i%13 in (0,1,z)) for i,v in enumerate(x)),key)
    sig=[[t[j*b0:(j+1)*b0] for j in range(b//b0)] for b0 in [13] for t in w]
    collisions=[]
    miss=[]
    for i,j in itertools.product(range(2),repeat=2):
        for r,v in enumerate(w[i]):
            for s in f:
                l=(s-r+b-1)//b
                if l==0 and i!=j:continue
                if w[j][(r-s)%b]==v:
                    require(l==1 and i==j==0,('bad fixed',key,s,r))
                    collisions.append(['F',s,r,v])
            for a in d:
                if w[j][(r+a)%b]==v:
                    require(r+a<b and i==j==0,('bad offset',key,a,r))
                    collisions.append(['D',a,r,v])
    for i in (0,1):
        for r,v in enumerate(w[i]):
            need=set(range(v))-{w[i][r-s] for s in steps(key,[1]) if s<=r}
            for m in sorted(need):
                require(i==1,('incomplete first',key,r,m))
                ports=[a for a in d if r+a<b and w[0][r+a]==m]
                prev=[[s for s in steps(key,[1]) if r<s<=r+b and row[r+b-s]==m] for row in w]
                require(ports or all(prev),('missing',key,r,m))
                miss.append(dict(position=r,value=m,offsets=ports,previous=prev))
    last=max(i for i in range(b) if w[0][i]!=w[1][i])
    require(last+1+u==b,key)
    marker={'Sharp':[5,83,161],'Few':[10],'Low':[10,19],'Solo':[10,32],'Four':[5,12,77]}[key]
    if key=='Sharp':
        require([{j for j in range(5,b,13) if t[j]==2} for t in w]==[{5,161},{83}],key)
        require(all(any((x+i*d)%b not in marker for i in range(4)) for x in marker
                    for d in range(13,b,13)),('orbit',key))
    else:require(all(any(t[j]!=(v+l)[i+j] for j in marker) for t,v,l in itertools.product(w,repeat=3)
                for i in range(13,b,13)),('alignment',key))
    first_bad=None
    missing=mex(steps(key,[]),b)
    for i,(a,v) in enumerate(zip(missing,w[0])):
        if a!=v:first_bad=[i,v,a];break
    return w,dict(rows=[[''.join(map(str,row)) for row in part] for part in sig],
        marker=marker,collisions=collisions,missing=miss,last=last,empty_source_first_mismatch=first_bad)

def example(key,n,w):
    B,F,D,z,k,H,peak,u=FAMILIES[key]
    T=source(n)
    S=steps(key,T)
    m=B*(192*n-120)-min(D)
    p=B*192*n*2**n
    require(len(S)==k and max(S)==m and 2**m<=p**(192*B),(key,n))
    g=mex(S,p+m)
    require(g[:m]==g[p:] and rotation(g[:p])==p,('period',key,n))
    require(max(g)==H and g[peak]==H,('height',key,n))
    word=bytes(int(i in (0,1,z)) for i in range(13))
    require(rotation(word)==13 and bytes(int(not x) for x in g)==word*(len(g)//13)+word[:len(g)%13],key)
    src=mex(T,(len(g)+B-1)//B)
    require(rotation(bytes(int(v==0) for v in src[:p//B]))==p//B,key)
    require(g==b''.join(w[int(v>0)] for v in src)[:len(g)],('code',key,n))
    return dict(n=n,M=m,p=p,peak=peak,H=H,count=k,terms=len(g),period_sha256=hashlib.sha256(g[:p]).hexdigest())
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--through',type=int,default=5)
    ap.add_argument('--out',type=Path)
    ap.add_argument('--moves',nargs=2,metavar=('FAMILY','N'))
    a=ap.parse_args()
    if a.moves:
        key,n=a.moves;n=int(n);require(n>=2,'n>=2')
        print(json.dumps(steps(key,source(n))))
        return
    data={}
    for name in FAMILIES:
        b=FAMILIES[name][0]
        w,t=table(name)
        for j in range(64):
            T=[1]+[2+i for i in range(6) if j>>i&1]
            src=mex(T,40)
            g=mex(steps(name,T),40*b)
            require(g==b''.join(w[int(v>0)] for v in src),(name,T))
        data[name]=dict(table=t,sources=64,examples=[example(name,n,w) for n in range(2,a.through+1)])
        print(name,'checked',flush=True)
    # The threshold counterexample with odd m=1,3,5,31 and 101.
    other=[]
    for m in (1,3,5,31,101):
        M=13*m+9;p=3*M-1
        g=mex([2,3,5,8,9,10,M-7,M],p+M)
        require(max(g)==5 and g[:M]==g[p:] and rotation(g[:p])==p and p>2*M+8,m)
        other.append([m,M,p])
    example4=[2,5,6,8,11,20]
    g=mex(example4,46)
    require(rotation(g[:26])==26 and g[:20]==g[26:] and max(g)==4,'paired')
    data['totals']=dict(terms=sum(r['terms'] for a in data.values() for r in a['examples']),
      small_sources=64*len(FAMILIES),old_eight=other,old_six=[20,26],status='PASS')
    txt=json.dumps(data,indent=2,ensure_ascii=False)+'\n'
    if a.out:a.out.write_bytes(txt.encode())
    else:print(txt)
    print(data['totals'])
if __name__=='__main__':main()
