"""Pure Python direct verification and reusable step-set generator. Python >= 3.10."""
import argparse, hashlib, json
COUNTER=(1,2,6,7,8,9,15,23,28,33,37,42,50,51,63,71,73,75,79,82,87,104,110,117,118,119,130,133,137,141,169,186,191)
PAR={
 117: (24,(2,3,5,8,11,22,30,37,43,54,63,74,80,87,106),10,90,7),
 208: (15,(2,3,5,8,10,28,37,69,74,134,171),7,177,5)}
HIGH={
 117:['3434','3434','5653','5653','3465','3464','5787','5786','9,10,7,8'],
 208:['3434']*5+['3456','5656','5653','5343']+['4343']*4+['4565','5656','5675']}
CHANGES={117:{90:9,112:7,114:8,116:9},208:{177:6,179:7,192:7,194:5,205:5,207:6}}

def need(b,message):
    if not b:raise ValueError(message)
def pair(w):
    a=[]
    for string in HIGH[w]:
        x,y,z,t=map(int,string.split(',') if ',' in string else string)
        a.extend([0,0,1,1,2,2,x,0,y,1,z,2,t])
    b=a[:]
    for r,x in CHANGES[w].items():b[r]=x
    need(len(a)==w,'width')
    return bytes(a),bytes(b)
def sg(S,n):
    # Raw game recurrence only. No predicted labels or periods in the generator.
    v=sorted(set(S))
    need(all(s>0 for s in v),'positive moves')
    g=bytearray()
    for i in range(n):
        used=0
        for s in v:
            if s>i: break
            used |= 1<<g[i-s]
        g.append((~used & (used+1)).bit_length()-1)
    return bytes(g)
def outcome(S,n):
    p=bytearray()
    for i in range(n):
        p.append(not any(p[i-s] for s in S if s<=i))
    return bytes(p)
def encode(w,S):
    d,F,_,_,_=PAR[w]
    need(all(t>0 for t in S),'input')
    return sorted(set(F)|{w*t-d for t in S})
def family(w,n):
    need(n>=2,'n >= 2')
    return encode(w,COUNTER+(192*n-120,))
def checktable(w):
    d,F,h,r0,v0=PAR[w];a,b=pair(w)
    fixed=0;shift=0;missing=[];equal=[]
    for x,X in ((1,a),(0,b)):
        for r,v in enumerate(X):
            need((v==0)==(r%13 in (0,1,7)) and v<=h,'profile')
            options={X[r-s] for s in F if r>=s}
            for s in F:
                for Y in ((X,) if s<=r else (a,b)):
                    fixed+=1
                    need(Y[(r-s)%w]!=v,('short',x,r,s))
            for y,Y in ((1,a),(0,b)):
                shift+=1
                if Y[(r+d)%w]==v:
                    equal.append([r,v])
                    need(x==y==1 and r+d<w,'bad variable edge')
            for z in set(range(v))-options:
                missing.append([r,z])
                need(x==0 and r+d<w and a[r+d]==z,'missing value')
    need(a[-1]!=b[-1] and a[r0]==v0 and b[r0]!=v0,'read')
    for j in range(1,w):
        need(any({a[i],b[i]}.isdisjoint({a[(i+j)%w],b[(i+j)%w]}) for i in range(w)),('sync',j))
    return dict(width=w,short_comparisons=fixed,long_comparisons=shift,AA_coincidences=equal,missing_in_B=missing)
def small():
    # Every positive rule whose outcomes are pure d must avoid differences of its losing residues.
    total=survive=0
    for d in range(1,13):
        for bits in range(1<<(d-1)):
            S=[j for j in range(1,d) if bits>>(j-1)&1]
            g=sg(S,d)
            safe=[t for t in range(d) if all(g[i] or g[(i+t)%d] for i in range(d))]
            total+=1
            if set(S)<=set(safe):
                survive+=1
                need(all(g[i]!=g[(i+t)%d] for i in range(d) for t in safe),('rigidity',S))
    return dict(prefix_candidates=total,viable_prefixes=survive)
def examples(w,n):
    # Equality for M consecutive heaps suffices for pure repetition.
    S=family(w,n);M=max(S)
    step=192*w
    P=step*n*2**n
    need((len(S),M)==((49,22464*n-14064) if w==117 else (45,39936*n-24975)),'cost')
    g=sg(S,P+M)
    need(g[P:]==g[:M],'prefix from zero')
    word=g[:P]
    need((word+word).find(word,1)==P,'primitive SG period')
    d,F,h,r,v=PAR[w]
    need(max(word)==h,'height')
    need(all((x==0)==(i%13 in (0,1,7)) for i,x in enumerate(g)),'outcomes')
    src=outcome(COUNTER+(192*n-120,),P//w)
    need(bytes(x==v for x in word[r::w])==src,'decoding')
    a,b=pair(w)
    need(word==b''.join(a if bit else b for bit in src),'table agreement')
    return dict(width=w,n=n,cardinality=len(S),max_step=M,period=P,heaps=P+M,max_sg=h,
                first_sg=list(g[:13]),sha256=hashlib.sha256(word).hexdigest())
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--through',type=int,default=4)
    ap.add_argument('--moves',nargs=2,type=int,metavar=('WIDTH','N'))
    opts=ap.parse_args()
    if opts.moves:
        w,n=opts.moves
        print(json.dumps(family(w,n)))
        return
    need(opts.through>=2,'range')
    rules=small()
    tables=[checktable(w) for w in PAR]
    for w in PAR:
        a,b=pair(w)
        for bits in range(64):
            T=[j+1 for j in range(6) if bits>>j&1]
            p=outcome(T,25)
            need(sg(encode(w,T),25*w)==b''.join(a if x else b for x in p),('general',w,T))
    rows=[examples(w,n) for w in PAR for n in range(2,opts.through+1)]
    print(json.dumps(dict(status='PASS',small=rules,tables=tables,subset_cases=128,
      examples=rows,total_family_heaps=sum(x['heaps'] for x in rows)),indent=2))
if __name__=='__main__':main()
