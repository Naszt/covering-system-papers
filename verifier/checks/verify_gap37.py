"""Minimum gap between integer moduli: exclude gap 37.

Default: verify the totals from the recorded finite sums.
--recompute: regenerate the large sieve blocks and prime layers as well.
"""
import argparse
from bisect import bisect_right
from fractions import Fraction as Q
from math import gcd, isqrt, prod

import numpy as np
from numba import get_num_threads, njit, prange, set_num_threads

PRIME_COUNT = 100_000
SCALE = 10**29
S = 10**18
P = 509
B = 30_100_000_000
M = 100_100_000_000
J, H, U = 18000, 8, 2000
DIMS = 9 * 6 * 4 * 3
BANDS = ((2400,380),(5200,395),(11500,395),(23000,385),
         (45000,370),(85000,355),(150000,320),(230000,290))
LONG_BANDS = BANDS[:-2] + ((150000,355),(300000,345),(600000,325),(1000000,300))


def ceiling(numerator, denominator):
    return -(-numerator // denominator)


def primes_through_tail():
    limit = 1_400_000
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((limit - p * p) // p + 1)
    result = [p for p in range(limit + 1) if sieve[p]][:PRIME_COUNT]
    assert len(result) == PRIME_COUNT
    return result


def cubic_tail(primes, start):
    """Return a scaled integer upper bound on the cubic tail coefficient."""
    n = len(primes)
    log_lower = 11
    assert 11**11 < n * 4**11
    bound = Q(1, n**3 * log_lower**3)
    falling = 1
    for k in range(13):
        bound += Q(falling, n**2 * 2**(k+1) * log_lower**(3+k))
        falling *= 12-k
    bound *= Q(32, 27) / (1 - Q(15, n*log_lower))
    price = ceiling(bound.numerator*SCALE, bound.denominator)

    for prime in reversed(primes[start:]):
        gap = prime - 1
        increment = 7*prime**2 - 2*prime + 1

        def extend(ticks):
            denominator = 27 * (100-ticks) * ticks**2 * gap**3
            numerator = 4_000_000*SCALE + (denominator + 2700*ticks**2*increment)*price
            return ceiling(numerator, denominator)

        low, high = 5, 50
        while low < high:
            mid = (low+high)//2
            if extend(mid) <= extend(mid+1):
                high = mid
            else:
                low = mid+1
        price = extend(low)
    return price


@njit
def lower_ranks(probs, p, tick):
    # Move integer mass by the rounded-down survival probabilities.
    last = len(probs)-1
    for x in range(last-1, 0, -1):
        a = probs[x]
        if a == 0:
            continue
        flow = 1000*(a//(1000-tick))//p
        probs[x] -= flow
        y = x+x
        while flow > 0 and y < last:
            again = flow//p
            probs[y] += flow-again
            flow = again
            y += x
        probs[last] += flow


@njit
def stop_loss_lower(probs, threshold):
    # Split the mass into two limbs before multiplication.
    high = low = 0
    for i in range(1, (threshold+999)//1000):
        value = probs[i]
        high += (value//100000000)*(threshold-1000*i)
        low += ((value%100000000)*(threshold-1000*i)+999)//1000
    return high, low


def prime_fees(primes, smooth, parity, cutoff=230000):
    bands = LONG_BANDS if parity == 2 else BANDS
    end = bisect_right(primes, cutoff)
    assert primes[end] > cutoff and cutoff <= bands[-1][0]
    schedule = [(p, (500 if parity == 2 and p == 2 else 0) if p<=smooth
                 else next(t for b,t in bands if p<=b)) for p in primes[:end]]
    last = max((p-1)*t for p,t in schedule)//1000+1
    assert last < 400000 and (S//10**8)*10**8 < 2**63
    probs = np.zeros(last+1, dtype=np.int64)
    probs[1] = S
    first = third = SCALE
    spent = 0
    for p,tick in schedule:
        d = p-1
        if p > smooth:
            threshold = d*tick
            whole, part = stop_loss_lower(probs,threshold)
            # E min(V,t) >= E min(V_lower,t).
            correction = 100000000*int(whole)+1000*int(part)
            amount = 1000*first - threshold*SCALE + correction*(SCALE//S)
            assert amount >= 0
            spent += ceiling(amount,(1000-tick)*d)
        lower_ranks(probs,p,tick)
        first += ceiling(1000*first,(1000-tick)*d)
        third += ceiling(1000*(7*p*p-2*p+1)*third,(1000-tick)*d**3)
    assert probs.sum() == S and probs.min() >= 0
    tail = ceiling(third*cubic_tail(primes,end), SCALE)
    return Q(spent,SCALE), Q(tail,SCALE)


@njit
def lower_bins(primes, ticks, stop):
    table = np.zeros(stop+1, dtype=np.int64)
    table[0] = 10**16
    for p, tick in zip(primes, ticks):
        for i in range(tick, stop+1):
            table[i] += table[i-tick]//p
    return table


def smooth_tail(primes, bound, parity):
    # dyadic log bins. bit_length evaluates the inequalities exactly.
    bins = 2048
    ticks = [int(p**bins).bit_length() for p in primes]
    stop = (bound**bins).bit_length()-1
    mass = prod(Q(p,p-1) for p in primes)
    assert 2*mass*10**16 < 2**63
    table = lower_bins(np.array(primes), np.array(ticks), stop)
    result = mass-Q(int(table.sum()),10**16)
    if parity == 2:
        result += (mass-Q(int(table[:stop-ticks[0]+1].sum()),10**16))/2
    return result


@njit
def head(limit):
    ring=np.zeros(38,np.int64)
    for n in range(40,limit+1):
        v=(S+n-1)//n if n%3==0 else (2*S+3*n-1)//(3*n)
        ring[n%38]=max(ring[(n-1)%38],ring[(n-37)%38]+v)
    return ring[limit%38]


def harmonic(start,limit):
    count=(limit-start)//37+1
    j=0
    ticks=0
    while j<count:
        k=min(count,j+max(1,j//1000))
        ticks+=ceiling((k-j)*S,start+37*j)
        j=k
    return Q(ticks,S)


def without_two(full=False):
    limit=50000000000
    split=10000000
    fees=Q(54837310335+2460980748,10**12)
    rem=Q(43589387090,10**12)
    if full:
        ps=primes_through_tail()
        assert sum(prime_fees(ps,1201,1))<=fees
        assert smooth_tail(ps[:bisect_right(ps,1201)],limit,1)<=rem
    a=int(head(split))
    assert a==331073626041069980
    rest=harmonic(split+1,limit)
    values=[rest,Q(1,3)+Q(a,S)+rest+fees+rem,harmonic(4,limit)+fees+rem]
    print([ceiling(v.numerator*10**12,v.denominator) for v in values])
    assert max(values)<1


def binary_log_tick(n, scale=8):
    assert isinstance(n,int) and n>=1 and isinstance(scale,int) and scale>=1
    return (n**scale).bit_length()-1


def prime_power_scores(primes, limit, scale=8):
    values, weights=[],[]
    for p in primes:
        value=p; weight=binary_log_tick(p,scale)
        while value<=limit:
            values.append(value);weights.append(weight)
            value*=p
    assert binary_log_tick(limit,scale)<65536
    return np.asarray(values,dtype=np.int64),np.asarray(weights,dtype=np.uint16)


@njit
def score_segment(start, stop, powers, weights):
    scores=np.zeros(stop-start,dtype=np.uint16)
    for index in range(len(powers)):
        q=powers[index]
        first=((start+q-1)//q)*q
        for n in range(first,stop,q):
            scores[n-start]+=weights[index]
    return scores


def log_separation_holds(start,stop,largest_prime,limit,scale=8):
    threshold=binary_log_tick(start,scale)-(limit.bit_length()-1)
    return (binary_log_tick(stop-1,scale)-binary_log_tick(largest_prime+1,scale)
            <threshold)


@njit
def packed_candidates(smooth,start,gap,scale,ring):
    positions=np.flatnonzero(smooth)+start
    values=np.zeros(len(positions),dtype=np.int64)
    baseline=ring[(start-1)%(gap+1)]
    best=baseline; predecessor=-1
    for index in range(len(positions)):
        n=positions[index]
        while predecessor+1<index and positions[predecessor+1]<=n-gap:
            predecessor+=1
        if n>=gap+2:
            if n-gap<start:
                earlier=ring[(n-gap)%(gap+1)]
            else:
                earlier=values[predecessor] if predecessor>=0 else baseline
            weight=2 if n%2==0 else 1
            ticks=(weight*scale+n-1)//n
            candidate=earlier+ticks
            if candidate>best:best=candidate
        values[index]=best
    # Populate precisely the last gap+1 dense states, for the next block.
    end=start+len(smooth)-1
    cursor=len(positions)-1
    for n in range(end,end-gap-1,-1):
        if n<start:break
        while cursor>=0 and positions[cursor]>n:cursor-=1
        ring[n%(gap+1)]=values[cursor] if cursor>=0 else baseline


@njit
def smooth_mask(limit, largest_prime):
    factors = np.zeros(limit + 1, np.int32)
    p = 2
    while p * p <= limit:
        if factors[p] == 0:
            for n in range(p * p, limit + 1, p):
                if factors[n] == 0:
                    factors[n] = p
        p += 1
    smooth = np.zeros(limit + 1, np.bool_)
    smooth[1] = True
    for n in range(2, limit + 1):
        p = factors[n]
        if p == 0:
            smooth[n] = n <= largest_prime
        else:
            smooth[n] = p <= largest_prime and smooth[n // p]
    return smooth


@njit(parallel=True)
def independent_segment_ticks(starts,stops,thresholds,powers,weights,gap,scale):
    totals=np.zeros(len(starts),dtype=np.int64)
    counts=np.zeros(len(starts),dtype=np.int64)
    for i in prange(len(starts)):
        start=starts[i];stop=stops[i]
        smooth=score_segment(start,stop,powers,weights)>=thresholds[i]
        ring=np.zeros(gap+1,dtype=np.int64)
        packed_candidates(smooth,start,gap,scale,ring)
        totals[i]=ring[(stop-1)%(gap+1)]
        counts[i]=np.sum(smooth)
    return totals,counts


@njit
def factors_list(M):
    a=np.zeros(M+1,np.int32)
    for i in range(2,M+1):
        if not a[i]:
            for j in range(i,M+1,i):a[j]=i
    return a


@njit
def rank(q):
    return 1 if q<=97 else 2 if q<=P else 3


@njit
def tick(p):
    return 0 if p<=P else 380 if p<=2400 else 395 if p<=11500 else 385


@njit
def advance(a,p,t,b):
    for x in range(J-1,0,-1):
        for r in range(H+1):
            z=a[x,r]
            if not z:continue
            flow=1000*(z//(1000-t))//p
            a[x,r]-=flow
            y=2*x
            d=r+b
            while flow and (y<J or d<H):
                more=flow//p
                a[min(J,y),min(H,d)]+=flow-more
                flow=more
                y+=x
                d+=b
            a[J,H]+=flow


@njit
def rates(a,A,t):
    raw=np.zeros((H,U+1),np.int64)
    B=np.zeros(J+2,np.int64)
    R=np.zeros_like(B)
    for r in range(H+1):
        for j in range(J,0,-1):
            z=a[j,r]//10000000
            B[j]=B[j+1]+z
            R[j]=R[j+1]+(z+j-1)//j
        for v in range(1,U+1):
            i=A//(1000*v)+1
            j=2*A//(1000*v)+1
            small=max(0,(2000*(B[i]-B[j])+1000*B[j]-2*A*(R[i]-R[j])//v-1)//(1000-t))
            big=max(0,(1000*B[j]-2*A*R[j]//v-1)//(1000-t))
            equal=max(0,(1000*B[i]-A*R[i]//v-1)//(1000-t))
            for h in range(H):
                raw[h,v]+=small if h<r else equal if h==r else big
    return raw


@njit
def average38(raw):
    old=raw
    for q,lim,cap in ((7,3,1300),(5,4,540),(3,6,180),(2,9,32)):
        new=np.zeros((len(old)*lim,cap+1),np.int64)
        for h in range(len(old)):
            for v in range(1,cap+1):
                z=0
                for j in range(lim+13,-1,-1):
                    z=((q-1)*old[h,min(old.shape[1]-1,(j+(2 if q==2 else 1))*v)]+z)//q
                    if j<lim:new[h*lim+j,v]=z
        old=new
    return old


@njit(parallel=True)
def build(ps,ends):
    # Columns with h>=8 receive zero via index v=0.
    tab=np.empty((16,len(ends),8*DIMS,33),np.int32)
    for k in prange(16):
        a=np.zeros((J+1,9),np.int64)
        a[1,0]=S
        block=0
        for i in range(4,len(ps)):
            p=ps[i]
            if p>P and (block==0 or i==ends[block-1]+1):
                tab[k,block]=average38(rates(a,(ps[ends[block]]-1)*tick(p),tick(p)))//100
                block+=1
            if i<4+k%4 or 8<=i<8+k//4 or 101<=p<=107 or P<p<=523:continue
            advance(a,p,tick(p),rank(p))
    return tab


@njit(parallel=True)
def codes(a):
    key=np.zeros(len(a),np.int32)
    for m in prange(1,len(a)):
        x=np.int64(m)
        v=1
        shape=h=u=b=d=0
        while x>1:
            q=a[x]
            e=0
            while x%q==0:x//=q;e+=1
            if q==2:shape+=min(8,e-1)
            elif q==3:shape+=9*min(5,e)
            elif q==5:shape+=54*min(3,e)
            elif q==7:shape+=216*min(2,e)
            else:
                h+=rank(q)*e
                if q<=19:u+=1
                elif q<=97:b+=1
                if q>P:d+=1
                if u<4 and b<4:v*=e+1
        if h<8 and d<=2:
            key[m]=(((d*16+min(u,3)+4*min(b,3))*8*DIMS+DIMS*h+shape)*33+min(32,v))
    return key


@njit
def weight(ps,idx,tab,a,key,L,R):
    w=np.zeros(R-L,np.int64)
    for i,p in enumerate(ps):
        if p<=P:continue
        for m in range((L+p-1)//p,(R+p-1)//p):
            if a[m]>=p:continue
            x=key[m]
            n=m*p
            g=x//(33*8*DIMS)
            d=g//16
            val=np.int64(tab[g%16,idx[i],x//33%(8*DIMS),x%33])
            w[n-L]=val*(100 if d==0 else 161 if d==1 else 259)*(2 if m%2==0 else 1)*10000000//n
    return w


def suffix():
    set_num_threads(min(5, get_num_threads()))
    powers,weights=prime_power_scores([q for q in primes_through_tail() if q<=P],M)
    total=0
    for start in range(B+1,M+1,10**9):
        ls=list(range(start,start+10**9,10**6))
        assert all(log_separation_holds(x,x+10**6,P,M) for x in ls)
        a=np.array(ls)
        v,_=independent_segment_ticks(a,a+10**6,np.array([binary_log_tick(x)-(M.bit_length()-1) for x in ls]),powers,weights,37,S)
        total+=sum(map(int,v))
    assert ls[-1]+999999==M
    return total


@njit
def pack37(w,L,mask,start,m):
    ring=np.zeros(38,np.int64)
    for j in range(max(0,start-L),len(w)):
        n=L+j
        v=w[j]
        if mask[j]:
            z=n//(2 if n%2==0 else 1)
            v=(S+z-1)//z
            if m and gcd(m,z)==1:v-=v//m
        ring[n%38]=max(ring[(n-1)%38],ring[(n-37)%38]+v)
    return ring[(L+len(w)-1)%38]


@njit(parallel=True)
def batch(ps,idx,tab,a,key,powers,weights,ls,ts):
    out=np.zeros((len(ls),2),np.int64)
    for k in prange(len(ls)):
        L=ls[k]
        R=L+10000000
        w=weight(ps,idx,tab,a,key,L,R)
        mask=score_segment(L,R,powers,weights)>=ts[k]
        if w.min()<0 or np.any(w[mask]):out[k,0]=-1
        else:
            out[k,0]=w.sum()
            out[k,1]=pack37(w,L,mask,39,0)
    return out


def compute37():
    ps=np.array([p for p in primes_through_tail() if p<=23000])
    ends=[]
    idx=np.zeros(len(ps),np.int64)
    for i,p in enumerate(ps):
        if p<=P:continue
        if not ends or p*100>first*101 or tick(p)!=tick(first):
            ends.append(i)
            first=p
        ends[-1]=i
        idx[i]=len(ends)-1
    set_num_threads(min(7, get_num_threads()))
    tab=build(ps,np.array(ends))
    print('ready',tab.nbytes,flush=True)
    powers,weights=prime_power_scores([int(p) for p in ps if p<=P],B)
    a=factors_list(B//P+1)
    key=codes(a)
    w=weight(ps,idx,tab,a,key,1,10000001)
    mask=smooth_mask(10000000,P)[1:]
    assert not np.any(w[mask]) and w.min()>=0
    total=int(w.sum())
    cap=int(pack37(w,1,mask,39,0))
    print('first',total,cap,flush=True)
    cuts={61:cap-int(pack37(w,1,mask,61,0))}
    for r in range(39,61):
        m=r//gcd(r,2)
        cuts[r]=cap-int(pack37(w,1,mask,r+37,m))-(S+m-1)//m
    print('discounts',cuts,flush=True)
    assert min(cuts.values())==cuts[40]==8596882341966116
    assert min(v for r,v in cuts.items() if r!=40)==16452910523775930
    for start in range(1,B,500000000):
        ls=list(range(max(start,10000001),min(start+500000000,B+1),10000000))
        assert all(log_separation_holds(x,x+10000000,P,B) for x in ls)
        ts=np.array([binary_log_tick(x)-(B.bit_length()-1) for x in ls])
        out=batch(ps,idx,tab,a,key,powers,weights,np.array(ls),ts)
        assert out.min()>=0
        total+=sum(map(int,out[:,0]))
        cap+=sum(map(int,out[:,1]))
        print(ls[-1]+9999999,total,cap,(cap-total)/S,flush=True)
    return total,cap


def check37(full):
    without_two(full)
    total,cap=139559888537804259,855114366274427718
    rest=8503847606968573
    f=Q(2658700248577880590489317559,10**28)
    t=Q(91334926884540510544169279,5*10**28)
    ps=primes_through_tail()
    if full:
        assert compute37()==(total,cap)
        assert suffix()==rest
        assert prime_fees(ps,P,2,1000000)==(f,t)
    base=Q(cap-total+rest,S)+smooth_tail(ps[:bisect_right(ps,P)],M,2)+f+t
    worst=base-Q(8596882341966116,S)
    other=base-Q(16452910523775930,S)
    print([ceiling(v.numerator*10**12,v.denominator) for v in (base,worst,other)])
    assert other<worst<1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recompute", action="store_true")
    check37(parser.parse_args().recompute)
