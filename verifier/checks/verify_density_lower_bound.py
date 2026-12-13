"""Rational certificate for the density lower bound, 2026-12-13.
Self-contained edition of reciprocal_four_representatives.py.
Helpers from reciprocal_{prime_blocks,five_stage,seven_stage,nine_stage}.py.
"""
from fractions import Fraction as F
from math import prod, isqrt, factorial

S = 10**22
base = 4000
K = 2700
P = [2,3,5,7]
A = prod(F(p,p-1) for p in P)


def exp_upper(x):
    return sum(x**j/factorial(j) for j in range(100))+2*x**100/factorial(100)


def ceilrat(x,y):
    return (x+y-1)//y


def up(x):
    return ceilrat(x.numerator*S,x.denominator)


def lower_exp(x):
    return sum(x**j/factorial(j) for j in range(100))


def multiply(d,e):
    # Truncated convolution by packing nonnegative coefficients.
    assert max(d+e)<100*S and (100*S)**2*(K+1)<2**192
    def encode(f):
        return int.from_bytes(b''.join(x.to_bytes(24,'little') for x in f),'little')
    a = (encode(d)*encode(e)).to_bytes((2*K+1)*24,'little')
    return [ceilrat(int.from_bytes(a[j:j+24],'little'),S)
            for j in range(0,(K+1)*24,24)]


def harmonic(g):
    return sum(F(1,k) for k in range(1,int(g)+1))+(g-int(g))*F(1,int(g)+1)


def large(primes,old,bound,moment,ratio):
    # Group the primes above 100000 by their bin shifts.
    a = F(1)
    for p in primes:
        a = F((a*S*p)//(p-1),S)
    assert bound/a<lower_exp(F('.649')) and F('1.00001')*F('.649')<F('.65')
    c = F(4800)
    assert c*100001/(100001-c)<5100
    assert 2400*bound/old/(1-F(5100,100000))<=c
    top = 3200000
    assert top<10**8 and 2400<=100000
    flags = bytearray([1])*(top+1)
    for p in range(2,isqrt(top)+1):
        if flags[p]:
            flags[p*p::p] = bytes((top-p*p)//p+1)
    bins = {}
    remaining = 65*S//100
    k = 220
    assert F(base+1,base)**k>=1+c/(100001-c)
    # Precompute smallest integer p for each admissible k.
    threshold = [top+1]
    for j in range(1,k+1):
        power = F(base+1,base)**j
        boundp = c*power/(power-1)
        threshold.append(ceilrat(boundp.numerator,boundp.denominator))
    for p in range(100001,top+1):
        if flags[p]:
            while k>1 and p>=threshold[k-1]:
                k -= 1
            bins[k] = bins.get(k,0)+ceilrat(S,p-1)
            remaining -= S//(p-1)
    assert remaining>0 and top>=threshold[k]
    bins[k] += remaining
    v = sum(z*(up(F(base+1,base)**(50*j))-S) for j,z in bins.items())
    assert v<2*S*S
    moment *= 8
    assert exp_upper(F(2))<8
    ratio = up(F(ratio,S)/(1-4*F(5100,100000)))
    e = [S]
    for i in range(1,K+1):
        e.append(ceilrat(sum(j*z*e[i-j] for j,z in bins.items() if j<=i),i*S))
    return e,moment,ratio

beta = F('0.91')
eta = F('0.00001')
rank = 4
c = rank/harmonic(rank)
Q = 18/harmonic(rank)
assert Q>=8
dc = F('10.2')*c+F(8,3)-F('2.2')
rc = F('58.2')*c+F(40,3)+F('13.2')
assert rc>F('1.2')*c+F('29.2') and rc>F('49.2')*c-F(32,3)+F('13.2')
t0 = A/Q
alpha = F(11,5)/A
slope = (1-alpha*t0)/(1-t0)
assert 0<alpha<slope<2

def correction(f):
    return (alpha-1)*f(0)+(slope-alpha)*f(t0)+(1-slope)*f(1)

plans = [
    (17651542, [11,13,17,19,23,29,31,37], [69,9999858,9999365,9968577,10747977,15544514,15379722,19484923]),
    (23057447, [13,11,17,19,23,29,31,37], [9999991,107,9999962,9931705,9004453,16614173,15625092,17814965]),
    (3732822, [17,11,13,19,23,29,31,37], [7291304,9999854,0,9951744,6540643,10091824,11517533,13902466]),
    (968164, [19,11,13,17,23,29,31,37], [5817676,9984919,9241374,0,8277710,11421473,12349435,14233357]),
    (147964, [23,11,13,17,19,29,31,37], [48983,8984506,10961036,9241864,0,15072951,15814417,16553367]),
    (216873, [29,11,13,17,19,23,31,37], [28,9997239,9843569,9685590,15787899,0,15662934,16459735]),
    (7965266, [11,17,13,19,23,29,31,37], [22867,9999998,0,9037614,13941484,17840450,18423881,19405449]),
    (6409090, [11,19,13,17,23,29,31,37], [8333,10000004,9999996,0,12375410,17523764,17498835,19903786]),
    (10955091, [11,23,13,17,19,29,31,37], [1038770,9999916,10000003,10031738,0,6290,19976460,19109595]),
    (292274, [13,17,11,19,23,29,31,37], [9926398,83004,184129,10433383,13150161,16334042,17117655,18407035]),
    (662879, [13,19,11,17,23,29,31,37], [9818470,245584,9985283,282706,12294875,16260516,16846640,18224363]),
    (1581176, [13,23,11,17,19,29,31,37], [9987170,417,9858558,11529397,0,12979775,16471515,19479430]),
    (10558521, [17,19,11,13,23,29,31,37], [9999991,9999404,0,0,8589790,9460001,12112379,14740337]),
    (6235157, [17,23,11,13,19,29,31,37], [10000001,9874608,0,7272439,0,10162819,12556838,15044049]),
    (9565734, [19,23,11,13,17,29,31,37], [9999997,8571469,6401275,0,0,9645345,12289449,14986184]),
]


def split(w,k):
    if k==0:
        assert w==1
        return [(0,F(1))]
    step = F(base+1,base)
    lower = step**(k-1)
    frac = (w-lower)/(lower*(step-1))
    assert 0<=frac<=1
    return [(k-1,1-frac),(k,frac)]


def early(primes,G):
    ps = primes[4:12]
    assert ps==[11,13,17,19,23,29,31,37]
    def product(J,values):
        return prod(z for i,z in enumerate(values) if J>>i&1)
    M = [F(1,product(J,[p-1 for p in ps])) for J in range(256)]
    C,D,V = [[F(0)]*256 for _ in range(3)]
    ratio = S
    assert sum(t for t,_,_ in plans)==10**8
    for t,order,Y in plans:
        assert t>0 and sorted(order)==ps and len(Y)==8
        theta = F(t,10**8)
        g = [F(n,10**7) for n in Y]
        assert all(0<=a<=7 for a in g)
        x = [a/(p-1-a) for p,a in zip(ps,g)]
        for p,a,y in zip(ps,g,x):
            assert a*(1+y)/(p-1)==y
        ratio = max(ratio,up(prod(1+y*(3*p-1)/(p-1)**2 for p,y in zip(ps,x))))
        pos = [ps.index(p) for p in order]
        a = A
        old = [None]*8
        for i in pos:
            old[i] = a
            a *= F(ps[i],ps[i]-1)
        for J in range(256):
            w = product(J,[1+y for y in x])
            V[J] += theta*w
            if J:
                i = next(i for i in reversed(pos) if J>>i&1)
                C[J] += theta*(w-(1+x[i])*harmonic(g[i])/old[i])
                D[J] += theta*(w-(1+x[i])*min(1,g[i]))
    C = [F(up(c),S) for c in C]
    D = [F(int(c*S),S) for c in D]
    V = [F(up(c),S) for c in V]
    total = err = charge = 0
    d = [0]*(K+1)
    power = F(base+1,base)
    moment = 0
    old = A*sum(M)
    for J in range(256):
        lo,hi = -1,K
        while hi>lo+1:
            k = (lo+hi)//2
            if power**k>=V[J]:
                hi=k
            else:
                lo=k
        assert power**hi>=V[J]
        for deg,wt in split(V[J],hi):
            d[deg] += up(M[J]*wt)
        moment += up(A*M[J]/old*(V[J]*power)**50)
        if J:
            e = C[J]-beta
            L = eta+D[J]/A
            charge += M[J]*min(max(e,0),max(0,A*(L-e)/(Q-A)))
            total += A*M[J]*correction(lambda t:max(0,e-t*L))
            last = h = 0
            for n in G:
                total += A*M[J]*(n-last)*max(0,e-h*L)
                h += F(1,n)
                last = n
            err += A*M[J]*max(0,e-h*L)
    print('early',float(total),float(err))
    return d,total,err,old,moment,ratio,charge


def cost(d,e,V,h):
    # V lower bound for H_g / A_old. d and e unnormalised.
    W = [S]
    for _ in range(K):
        W.append(W[-1]+ceilrat(W[-1],base))
    f = e.copy()
    f[0] -= S
    assert min(f)>=0
    p = [0]*(K+2)
    q = [0]*(K+2)
    for j in range(K,-1,-1):
        p[j] = p[j+1]+f[j]
        q[j] = q[j+1]+f[j]*W[j]
    assert h<A
    scale = (1-h/A).denominator*((beta+h*eta)*S).denominator
    b = int((beta+h*eta)*S*scale)
    slope = int((1-h/A)*scale)
    intercept = int((1-V)*S*scale)
    assert intercept==(1-V)*S*scale
    j = K+1
    ans = 0
    for z,w in zip(d,W):
        v = intercept+(w-S)*slope
        while j and v*W[j-1]>b*S:
            j -= 1
        ans += z*(v*q[j]-b*S*p[j])
    return A*ans/(S**4*scale)


def fees(d,e,V,G):
    a = correction(lambda t:cost(d,e,V,F(t)))
    assert a<=0
    budget = -a/(A*(1-alpha))
    h = last = 0
    for n in G:
        a += (n-last)*cost(d,e,V,h)
        h += F(1,n)
        last = n
    return a,cost(d,e,V,h),budget


def check():
    G = [n for n in range(1,41) if not any(n%p==0 for p in (11,13,17,19,23,29,31,37))]
    assert len(G)>=24
    G = G[:24]
    N = 10**8
    assert exp_upper(F('18.42'))<N<lower_exp(F('18.43'))
    assert exp_upper(F('2.91'))<F('18.42')<F('18.43')<lower_exp(F('2.92'))
    assert lower_exp(F('21.5'))>N*F('21.35')
    assert exp_upper(F('.577216')) < F('1.7811')
    bound = F('38.6')
    assert F('1.7811')*F('21.5')*(1+F(1,2*21**2))<bound
    T = F('19.82')
    flags = bytearray([1])*100001
    for p in range(2,isqrt(100000)+1):
        if flags[p]:
            flags[p*p::p] = bytes((100000-p*p)//p+1)
    primes = [p for p in range(2,100001) if flags[p]]
    assert primes[:4]==P
    d,total,err,old,moment,ratio,charge = early(primes,G)
    L = 37
    for H,params in [(80,('2','2.1','2.51','3.54')), (218,('3.97','4.55','4.76','5.76')),
                     (753,('9.34','11.33','11.04','13.16')), (4001,('29.19','39.14','32.64','37.93'))]:
        ps = [p for p in primes if L<p<=H]
        g,gg,h,jj = map(F,params)
        cutoff = isqrt(L*H)
        assert 0<g<gg<=L and 0<h<=jj<=L
        def quota(p):
            return g if p<=cutoff else gg
        def required(xs):
            ms = [(1+y)/(p-1) for p,y in zip(ps,xs)]
            z = S
            for m in ms:
                z = up(F(z,S)*(1+m))
            # g + h * sum(other) + jj * (product(other)-1-sum(other)).
            # Negative coefficient h-jj requires a lower bound.
            lo = sum(int(S*m) for m in ms)
            return [m*(quota(p)+(h-jj)*max(0,F(lo,S)-m)+jj*(F(z,S)/(1+m)-1)) for p,m in zip(ps,ms)]
        xs = [F(0)]*len(ps)
        for _ in range(13):
            xs = [F(up(y),S) for y in required(xs)]
        xs = [y+F(1,10**10) for y in xs]
        assert all(y>=r for y,r in zip(xs,required(xs)))
        e = [S]+[0]*K
        single = [0]*(K+1)
        first = single.copy()
        second = single.copy()
        pair = single.copy()
        single_lo = single.copy()
        pair_lo = single.copy()
        for p,y in zip(ps,xs):
            ratio = up(F(ratio,S)*(1+y*(3*p-1)/(p-1)**2))
            moment = up(F(moment,S)*(1+((1+y+F(28,100000))**50-1)/p))
            assert y<F('.10')
            lo, k = 0,400
            assert F(base+1,base)**k>=1+y
            while k>lo+1:
                mid = (k+lo)//2
                if F(base+1,base)**mid>=1+y:
                    k = mid
                else:
                    lo = mid
            assert k>=2
            parts = [(deg,up(wt),int(S*wt)) for deg,wt in split(1+y,k)]
            den = S*(p-1)
            for deg,upper,lower in parts:
                for j in range(401):
                    pair[j+deg] += ceilrat(single[j]*upper,den)
                    pair_lo[j+deg] += single_lo[j]*lower//den
            for deg,upper,lower in parts:
                single[deg] += ceilrat(upper,p-1)
                target = first if quota(p)==g else second
                target[deg] += ceilrat(upper,p-1)
                single_lo[deg] += lower//(p-1)
            for j in range(K,k-2,-1):
                e[j] += ceilrat(e[j-k+1]*parts[0][1]+(e[j-k] if j>=k else 0)*parts[1][1],den)
        multi = [a-b-c for a,b,c in zip(e,single_lo,pair_lo)]
        assert min(multi)>=0
        first[0] = second[0] = pair[0] = S
        a = b = 0
        for group,quota in zip((first,second,pair,multi),(g,gg,h,jj)):
            aa,bb,cc = fees(d,group,F((S*harmonic(quota))//old,S),G)
            charge += cc
            a += aa
            b += bb
        print("stage",H,float(a),float(b))
        total += a
        err += b
        d = multiply(d,e)
        old *= prod(F(p,p-1) for p in ps)
        L = H
    for H,g,c in [(24007,110,F('134.08')),(100000,480,F(549))]:
        ps = [p for p in primes if L<p<=H]
        e = [S]+[0]*K
        z = S
        k = 400
        for p in ps:
            y = c/(p-c)
            z = up(F(z,S)*(1+(1+y)/(p-1)))
            ratio = up(F(ratio,S)*(1+y*(3*p-1)/(p-1)**2))
            moment = up(F(moment,S)*(1+((1+y+F(28,100000))**50-1)/p))
            assert F(base+1,base)**k>=1+y
            while k>1 and F(base+1,base)**(k-1)>=1+y:
                k -= 1
            assert y<F('.10')
            for j in range(K,k-1,-1):
                e[j] += ceilrat(e[j-k],p-1)
        assert g<=L and F(z,S)*g<=c
        a,b,cc = fees(d,e,F((S*harmonic(g))//old,S),G)
        charge += cc
        print("stage",H,float(a),float(b))
        total += a
        err += b
        d = multiply(d,e)
        old *= prod(F(p,p-1) for p in ps)
        L = H
    e,moment,ratio = large(primes,old,bound,moment,ratio)
    a,b,cc = fees(d,e,F((S*harmonic(2400))//old,S),G)
    charge += cc
    print('final stage',float(a),float(b))
    total += a
    err += b
    overflow = bound*F(moment,S)/F('1.95')**49
    assert prod(1-F(1,p*p) for p in primes if p<=1000)<F('.61')
    assert F(base+1,base)**K>F('1.95')
    tail = (F('.61')*bound**3*F(ratio,S)/(1-F(6,N*T))/(N*T**2)
            *(F(1,N)+sum(F(factorial(4),factorial(4-j))/T**j for j in range(5))))
    print('total err overflow tail',*[float(x) for x in (total,err,overflow,tail)])
    print("charge",float(charge),float(dc*charge),float(6+rc*charge/(1-beta-total)))
    assert total<F('.017128') and charge<F('.003349')
    assert err<F('.000000017') and overflow<F('.000000024') and tail<F('.000001672')
    assert 1-beta-total>dc*charge
    assert 6+rc*charge/(1-beta-total)<F('12.354')
    price = (beta+A*eta)/(1-beta-total)
    miss = (err+overflow+tail)/(1-beta-total)
    print('price miss',float(price),float(miss))
    assert F('12.354')<price<F('12.488195') and miss<F('.00002349')
    gap = (F(1,32)-F('.00002349'))/F('12.488195')
    assert gap>F('.00250048')
    print('gap',float(gap))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()

