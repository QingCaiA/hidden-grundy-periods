"""Independently compute least preperiods and periods from complete heap windows."""

def cycle(moves):
    m = max(moves)
    seen = {}
    g = bytearray()
    for i in range(200000):
        if i >= m:
            w = bytes(g[-m:])
            if w in seen:
                a = seen[w]
                return a, i-m-a, g
            seen[w] = i-m
        options = {g[i-s] for s in moves if s <= i}
        g.append(next(v for v in range(len(moves)+1) if v not in options))
    raise RuntimeError('window not repeated within test budget')

def require(test):
    if not test:
        raise ValueError('example verification failed')

def check(S, target):
    a, p, g = cycle(S)
    require(a == 0 and p == target and p % 13 == 0)
    require(all((v == 0) == (i % 13 in (0,1,7)) for i,v in enumerate(g)))

base = {2,3,5,8,10}
for t in range(21):
    b = 2*t+1
    T = base | {9,13*b+2,13*(1+b)-4}
    require(len(T)==8 and max(T)==26*t+22)
    check(T,3*max(T)-1)
for n in range(2,21):
    for k in range(1,n//2+1):
        S = base | {13*n-4,13*(n+k)-4,26*n+2,13*(2*n+k)+2}
        require(len(S)==9 and max(S)==13*(2*n+k)+2)
        check(S,13*(10*n+3*k))
print('Verified 21 eight-move and 100 nine-move examples')
S = base | {22,35,54,67}
expected = {22:(191,312),35:(204,286),54:(22,65),67:(33,169)}
for s in sorted(S):
    a,p,g = cycle(S-{s})
    if s in expected:
        require((a,p)==expected[s] and p%13==0)
        require(all((v==0)==(i%13 in (0,1,7)) for i,v in enumerate(g)))
    else:
        require(any((v==0)!=(i%13 in (0,1,7)) for i,v in enumerate(g)))
    print(f'remove {s:2d} -> onset {a:3d}, period {p:3d}')
