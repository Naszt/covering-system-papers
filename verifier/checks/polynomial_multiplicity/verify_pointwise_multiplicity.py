"""Pointwise multiplicity via the scalar distortion bound, all prime powers."""
from verify_degree_credits import F, P, up, powbound, prime, depth, step, ceil

def calc(q,ds):
    M=H=F(1)
    flat={(1,0):P}
    total=F(0)
    for e in range(1,31):
        N=q**e
        n=prime(q,e)
        d=F(ds[e-1] if e<=len(ds) else 32,100)
        w=1/(1-d)
        a=w*F(3*N-1,(N-1)**2)
        g2=powbound(1+a,n)
        if e<=len(ds):
            g=powbound(1+w/(N-1),n)
            flat,credit=step(flat,q,e,0,0,d,10**5,max(2,depth(N,18)))
            fee=M*(g-1)-w*credit/(N-1)
            assert fee>=0
            if d:
                fee=min(fee,H*(g2-1)/a/(N-1)**2/(4*d*(1-d)))
            M=up(M*g)
        else:
            fee=H*(g2-1)/a/(N-1)**2/(4*d*(1-d))
        total+=up(fee)
        H=up(H*g2)
    total+=3*H*F(31**4,30**5*q**31)/(1-F(32,31)**4/q)
    print(q,ds[:8],ceil(total*10**9),flush=True)
    return total

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

if __name__ == "__main__":
    for q,ds,bound in [
        (2,[0,0,0,8,15,21,24,27]+[32]*22,11889142543),
        (3,[0,8,17,24,28]+[32]*19,5979434187),
        (4,[0,17,27,30]+[32]*15,3995601198),
        (5,[0,25,32]+[38]*11,3092253437),
        (7,[17,30,37]+[36]*10,1919336077),
        (8,[17,30,37]+[36]*10,1609607584),
    ]:
        value = calc(q,ds)
        assert ceil(value*10**9)==bound
