"""Independent exact mex/window certificates. Python 3.11+, no Lean imports."""
from itertools import combinations
from collections import Counter
import json

def check(t,msg):
    if not t: raise ValueError(msg)

def solve(S,j,limit=2400):
    S=tuple(sorted(S))
    check(len(set(S))==len(S) and min(S)>0,S)
    M=max(S)
    seq=bytearray()
    seen={}
    for i in range(limit+M):
        mask=0
        for s in S:
            if i<s:break
            mask|=1<<seq[i-s]
        x=(mask^(mask+1)).bit_length()-1
        check((x==0)==(i%13 in (0,1,j)),('zeros',S,i,x))
        seq.append(x)
        if len(seq)<M:continue
        key=bytes(seq[-M:])
        n=len(seq)-M
        if key not in seen:
            seen[key]=n
            continue
        a=seen[key]
        p=n-a
        w=bytes(seq[a:n])
        check((w+w).find(w,1)==p and seq[a:a+M]==seq[n:n+M],('period',S))
        check(a==0 or seq[a-1]!=seq[n-1],('onset',S))
        return dict(S=list(S),M=M,p=p,onset=a,height=max(seq),word=''.join(map(str,w)))
    return None

def classify7(S):
    S=set(S)
    if not {2,3,5,8}<=S:return None
    A=[s for s in S if s%13==9]
    if not A:return None
    a=(min(A)+4)//13
    rest=S-{2,3,5,8,min(A)}
    if 10 in rest and 11 not in rest:
        rest.remove(10)
        if len(rest)!=2:return None
        u,v=sorted(rest,key=lambda t:t%13)
        r,t=u%13,v%13
        if r not in (2,4) or t not in (9,11):return None
        b=v//13+1
        c=u//13
        if b<=a or c<1:return None
        phase=lambda i:3+(i//a)%2
        first=lambda d,h:min((d+i for i in range(a) if phase(d+i)==h),default=float('inf'))
        if first(c,4 if r==2 else 3)>=first(b,3 if t==9 else 4):return None
        if r==4 and abs(13*a-4+u-v) in S:return None
        return f'10/{r}/{t}'
    if 11 in rest and 10 not in rest:
        rest.remove(11)
        if len(rest)!=2:return None
        r,t=sorted(s%13 for s in rest)
        if r in (2,4) and t==4:return f'11/4/{r}'
    return None

def check4(S,M,p):
    if p<=max(13,M+6):return
    x=set(S)-{2,5,6,8,11}
    a,b=sorted((s+6)//13 for s in x if s%13==7)
    d,=[s//13 for s in x if s%13==6]
    check(2<=a<b and d>0 and p==13*(a+d) and (a+d)%b==0 and p+38<=2*M,S)

def games(N):
    for j,K,R,opts in [(4,{2,5,6,8,11},[2,5,6,7,8,11],[set()]),
          (7,{2,3,5,8},[2,3,4,5,8,9,10,11],[{10},{9,10},{11},{9,11},{10,11},{9,10,11}])]:
        avail=[i for i in range(13,N+1) if i%13 in R]
        for extra in opts:
            for long in combinations(avail,8-len(K)-len(extra)):
                s=K|extra|set(long)
                if j==7 and not any(i%13 in (4,9) for i in s):continue
                yield j,sorted(s)

def run(N=52):
    data={}
    for j,S in games(N):
        rec=data.setdefault(str(j),Counter())
        rec['checked']+=1
        result=solve(S,j)
        if result is None:
            rec['unresolved_at_cutoff']+=1
            continue
        if result['onset']:
            rec['transient']+=1
            continue
        rec['pure']+=1
        p,M=result['p'],max(S)
        if j==4:
            check4(S,M,p)
            if p>M+6:rec['above_M+6']+=1
        elif p>2*M+8:
            label=classify7(S)
            check(label is not None,('rejection',S,result))
            rec['above_2M+8']+=1
            rec[label]+=1
    tight=[]
    for a in (3,4,5,7,17,28,41):
        r=solve([2,5,6,8,11,13*a-6,13*(a+1)-6,13*(a+2)+6],4)
        check(r and not r['onset'] and r['p']==2*r['M']-38>r['M']+6,a)
        tight.append(r)
    pressure=[]
    for m in range(1,18):
        S=[2,3,5,8,9,10,13*m+2,13*m+9]
        r=solve(S,7)
        check(r and not r['onset'],m)
        if m%2:
            check(r['p']==3*r['M']-1 and r['height']==5 and classify7(S)=='10/2/9',m)
        else:
            check(r['p']==26 and r['height']==4 and classify7(S) is None,m)
        pressure.append(r)
    edge=solve([2,3,5,8,9,10,15],7)
    check((edge['onset'],edge['p'])==(22,52),'seven')
    witness={}
    for S in ([2,3,5,8,9,10,15,22],[2,3,5,8,9,10,15,24],[2,3,5,8,9,10,30,35],
              [2,3,5,8,9,10,30,50],[2,3,5,8,9,11,15,17],[2,3,5,8,9,11,17,30]):
        lab=classify7(S)
        check(lab is not None,S)
        witness[lab]=solve(S,7)
    check(len(witness)==6 and all(witness.values()),'six templates')
    return dict(N=N,window_limit=2400,exceptional=data,tight=tight,stress=pressure,
                transient_seven=edge,necessary_only=witness)
if __name__=='__main__':
    print(json.dumps(run(),ensure_ascii=False,indent=2,sort_keys=True))


