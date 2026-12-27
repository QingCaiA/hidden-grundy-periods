"""Local changes to the 192-column layout in Counter.Layout.
Pure Python >= 3.10. Bits at columns mean losing positions. Test all
assignments in the original table lemma, not the actual game alone.
"""
from itertools import product, combinations
from collections import Counter

Q=192
A=(0,3,13,16,30,47,57,83,96,127)
ports=(27,35,43,115,61,69,173,179,181)
offset=120
base=(1,2,6,7,8,9,15,23,28,33,37,42,50,51,63,71,73,75,79,82,87,
      104,110,117,118,119,130,133,137,141,169,186,191)

def encode(xs):
    return sum(1<<x for x in xs)

def bits(m):
    while m:
        yield (m&-m).bit_length()-1
        m&=m-1

def prepare(q,ports,offset):
    st,inv,echo,rest,neg,poss,zero,carry,bit=ports
    assert neg+offset==bit and rest+offset==echo+q
    full=(1<<q)-1
    def rotate(n,d): return (n >> d)|(n<<(q-d)&full)
    dyn=encode(ports)
    # Test the inactive row first. Only the two signals rest and neg
    # can be blocked by the lower bound on the long input.
    states=[]
    for active,p,r,x,y in product(range(2),repeat=5):
        if (p and not r) or (not active and (not p or not r or x or y)):continue
        c=p or y
        now=encode(i for i,v in zip(ports,[p,not p,p,r,not x,x and not c,not x and not c,x and c,x!=c]) if v)
        prior=((1<<rest if not p else 0)|(1<<carry if y else 0)) if active else 0
        prior_max=prior|(dyn & ~(1<<rest|1<<carry)) if active else 0
        far=(1<<neg if x else 0)|(1<<rest if not r else 0)
        far_max=far|(rotate(dyn,offset)&~(1<<neg|1<<rest))
        assert not now&far_max
        states.append((active,now,prior,prior_max,far,far_max))
    # Remove short shifts conflicting with potential losses at two ports.
    allowed=full^1
    for active,now,prior,prior_max,far,far_max in states:
        for d in range(1,q):
            if now&((now<<d)|(prior_max>>(q-d))):allowed&=~(1<<d)
    eligible=full&~(dyn | rotate(dyn,offset) | rotate(dyn,q-offset))
    banned=[encode({(i-j)%q for j in ports}|{(j-i)%q for j in ports}) for i in range(q)]
    bi=[[1<<((i-j)%q)|1<<((j-i)%q) for j in range(q)] for i in range(q)]
    def mask(indices):
        valid=allowed
        for k,i in enumerate(indices):
            valid&=~banned[i]
            for j in indices[:k]:
                valid&=~bi[i][j]
        return valid
    def check(a,cand,check_upper=False):
        ds=tuple(bits(cand))
        for idx,(active,now,prior,prior_max,far,far_max) in enumerate(states):
            prev=prior|a if active else 0
            curr=now|a
            inputs=curr<<q|prev
            hit=far
            for d in ds:hit|=inputs>>(q-d)
            if hit&full!=full^curr:return idx
            if check_upper:
                inp=curr<<q|(prior_max|a if active else 0)
                hit=far_max|rotate(a,offset)
                for d in ds:hit|=inp>>(q-d)
                assert hit&full==full^curr
        return len(states)
    def rows(a,cand):
        clauses=set()
        for active,now,prior,_,far,_ in states:
            prev=prior|a if active else 0
            curr=now|a
            inp=curr<<q|prev
            for i in bits(full&~(curr|far)):
                clauses.add(encode(d for d in bits(cand) if (inp>>(q+i-d))&1))
        return clauses
    def scan(removed,added):
        counts=Counter()
        for sub in combinations(A[1:],removed):
            old=tuple(i for i in A if i not in sub)
            keep=mask(old)
            pool=tuple(bits(eligible & ~encode(A)))
            choices={i:keep&~banned[i]&~encode({(i-j)%q for j in old}|{(j-i)%q for j in old}) for i in pool}
            for delta in combinations(pool,added):
                a=encode(old+delta)
                if a&rotate(a,offset):
                    counts[-1]+=1
                    continue
                cand=keep
                for i in delta:cand&=choices[i]
                for i,j in combinations(delta,2):cand&=~bi[i][j]
                idx=check(a,cand)
                counts[idx]+=1
                if idx==len(states):
                    assert cand==mask(old+delta)
                    assert check(a,cand,True)==len(states)
                    ans=solve(rows(a,cand),32)
                    print('Fits',old+delta,'<=32',ans,flush=True)
        print('remove',removed,'add',added,'attempts',sum(counts.values()),'far conflicts',counts[-1],
              'initial fails',counts[0],'all passed',counts[len(states)],flush=True)
    assert check(encode(A),encode(base),True)==len(states)
    assert mask(A)&encode(base)==encode(base)
    assert solve(rows(encode(A),mask(A)),32) is None
    print('Baseline checked',len(states),'states, eligible replacement columns', (eligible&~encode(A)).bit_count(),flush=True)
    return scan

def solve(rows,limit):
    # Exact hitting sets. Inclusion-minimal clauses suffice. Branch on
    # an uncovered clause, pruning by a packing of disjoint clauses.
    rs=[]
    for u in sorted(rows,key=int.bit_count):
        if not any(v&u==v for v in rs):rs.append(u)
    def branch(rows,chosen):
        if not rows:return sorted(chosen)
        avail=limit-len(chosen)
        used=0
        for m in rows:
            if not m&used:
                used|=m
                avail-=1
                if avail<0:return None
        for d in sorted(bits(rows[0]),key=lambda d:-sum(m>>d&1 for m in rows)):
            hit=branch([m for m in rows if not m>>d&1],chosen+[d])
            if hit is not None:return hit
    return branch(rs,[])

if __name__=='__main__':
    scan=prepare(Q,ports,offset)
    for removed,added in product(range(3),repeat=2):
        if removed or added:scan(removed,added)
