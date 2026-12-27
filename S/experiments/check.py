"""Independent legal-play recomputation. No Lean imports or network."""
def check(ok):
    if not ok:raise RuntimeError("numerical verification")
def compute(S,size,mex):
    seq=bytearray()
    for i in range(size):
        if mex:
            mask=0
            for s in S:
                if s>i: break
                mask |= 1<<seq[i-s]
            seq.append((mask^(mask+1)).bit_length()-1)
        else:
            seq.append(not any(seq[i-s] for s in S if s<=i))
    return seq
def verify(seq,M,N,d):
    # Two matching complete windows force equality forever by the recurrence.
    check(len(seq)>=N+d+M and seq[N:N+M]==seq[N+d:N+d+M])
    bad=[i for i in range(N) if seq[i]!=seq[i+d]]
    check(not N or bad[-1]==N-1)
    # On the periodic tail the shortest period divides any period.
    block=seq[N:N+d]
    k=d
    j=2
    while k>1:
        if k%j==0:
            check(block!=block[:d//j]*j)
            while k%j==0:k//=j
        j+=1
    return bad
def run(T,N,d,K):
    M=max(T)
    S=sorted([2,3,5,8,10]+[13*t-4 for t in T])
    check(len(set(S))==len(T)+5)
    p=13*d
    P=compute(T,N+d+M+100,False)
    G=compute(S,K+p+max(S)+50,True)
    verify(P,M,N,d)
    bad=verify(G,max(S),K,p)
    check(all((g==0)==(i%13 in [0,1,7]) and g<=6 for i,g in enumerate(G)))
    check(all((G[13*(i+min(T))+6]==4)==bool(P[i]) for i in range((len(G)-7)//13-min(T)+1)))
    print("source", (N,d),"coded",(K,p),"max_move",max(S),"max_SG",max(G),
          "mismatch",bad,"last_values",(G[K-1],G[K-1+p]))
    return P,G
base=[1,2,6,7,8,9,15,23,28,33,37,42,50,51,63,71,73,75,79,82,87,
      104,110,117,118,119,130,133,137,141,169,186,191]
for n in range(2,6):
    print("n",n)
    m=192*n-120
    P,G=run(base+[m],0,192*n*2**n,9)
    h=192*n+61
    L=384*n+62
    # Exhaust all plausible positive winning steps at h in the source prefix.
    candidates=[h-j for j in range(h) if P[j] and not any(
        P[i] and P[i+h-j] for i in range(L-(h-j)))]
    check(candidates==[m] and G[34]==6 and G[25]==G[25+13*m+11])
    print("probe",h,"prefix",L,"surviving steps",candidates)
print("Further examples, direct window tests")
for T,N,d,K in [([2,3,4],0,6,22),([1,2,6,11],1,12,26),([1,2,6,7,11],5,4,78),
                ([1,3,4],0,7,35),([1,4],0,5,9)]:
    print("T",T)
    run(T,N,d,K)
print("PASS")
