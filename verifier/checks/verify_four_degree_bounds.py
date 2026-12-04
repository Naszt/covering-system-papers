"""Full-prime upper bounds. All estimates use integers and rational arithmetic."""

from collections import defaultdict
from fractions import Fraction as F
from math import ceil, comb

from verify_f45_degree_bounds import power_up, primes, up


SCALE = 10**24
PARAMETERS = {
    2: (24, 8, [8, 20, 28, 33, 38, 40, 40, 40]),
    3: (10, 4, [20, 28, 35, 38, 38]),
    4: (6, 2, [17, 29, 33, 34]),
    5: (4, 1, [14, 28, 31, 35, 35]),
}


def gamma_table(q, K, e):
    N = q**e
    loss = {(i,j): 1-F(1, N**max(0, (K-i-2*j-1)//e))
            for i in range(q+1) for j in range(primes(q,2)+1)}
    table = {(r,s): sum(comb(r,i)*comb(s,j)*loss[i,j]
                        for i in range(r+1) for j in range(s+1))
             for r in range(q+1) for s in range(primes(q,2)+1)}
    return loss, table


def times_up(left, right):
    return (left*right+SCALE-1)//SCALE


def histogram_block(hist, limit, m, N, e, p, threshold):
    """Average over the binomial number of occupied new axes, including intermediate steps."""
    endpoint = defaultdict(int)
    correction = 0
    pk = (1-p)**m
    cumulative = F(0)
    # Folding conditional valuations >=16 onto 16 increases the positive correction.
    conditional = [ceil(SCALE*F(N-1,N**a)) for a in range(1,16)]
    conditional.append(ceil(SCALE*F(1,N**15)))
    for k in range(m+1):
        if not hist:
            break
        cumulative += pk
        endpoint_weight = ceil(SCALE*pk)
        visits = ceil(SCALE*(1-cumulative)/p)
        subtotal = 0
        for (r,s,d), weight in hist.items():
            endpoint[r,s,d] += times_up(weight, endpoint_weight)
            if threshold:
                subtotal += weight*max(0, threshold[r,s]-SCALE*d)
        correction += subtotal*visits
        if k == m:
            break
        next_hist = defaultdict(int)
        for (r,s,d), weight in hist.items():
            for a, chance in enumerate(conditional,1):
                new_d = d*(a+1)
                if new_d >= limit:
                    break
                next_hist[r+(e==1), s+(e==2), new_d] += times_up(weight,chance)
        hist = next_hist
        pk *= F(m-k,k+1)*p/(1-p)
    return endpoint, F(correction,SCALE**3)


def low_increment(coeff, e, N, m, omega):
    result = coeff.copy()
    for a in range(1,(len(coeff)-1)//e+1):
        factor = sum(comb(m,j)*comb(a-1,j-1)*omega**j
                     for j in range(1,min(m,a)+1))/N**a
        for i in range(len(coeff)-a*e):
            result[i+a*e] += coeff[i]*factor
    return result


def check(q, K, cut, percents):
    stop = cut+len(percents)
    delta = {e: F(percents[e-cut-1],100) if e>cut else F(0) for e in range(1,stop+1)}
    gamma = {e: gamma_table(q,K,e) for e in range(cut+1,stop+1)}
    limit = max(ceil(delta[e]*(q**e-1)+max(table.values())) for e,(_,table) in gamma.items())
    hist = {(0,0,1): SCALE}
    mean = second = F(1)
    coeff = [F(1)]+[F(0)]*(K-1)
    charges = []
    for e in range(1,stop+1):
        N, count, d = q**e, primes(q,e), delta[e]
        omega = 1/(1-d)
        p = omega/N
        u = omega*(3*N-1)/(N-1)**2
        threshold = {}
        if d:
            loss, table = gamma[e]
            threshold = {key: ceil(SCALE*(d*(N-1)+val)) for key,val in table.items()}
        if e>=K and e>2:
            flat = defaultdict(int)
            for (_,_,v), weight in hist.items():
                flat[0,0,v] += weight
            hist = flat
        cost = F(0)
        for first in range(0,count,64):
            m = min(64,count-first)
            growth1 = (1+omega/(N-1))**m
            growth2 = power_up(1+u,m)
            next_coeff = low_increment(coeff,e,N,m,omega)
            c1 = (mean*(growth1-1)-(sum(next_coeff)-sum(coeff)))/omega
            hist, correction = histogram_block(hist,limit,m,N,e,p,threshold)
            charge = c1
            if d:
                p1 = 1/((1-delta[1])*q)
                p2 = 1/((1-delta[2])*q**2)
                occupied = sum(
                    v*comb(q,i)*p1**i*p2**j*(
                        comb(first+m,j+1)-comb(first,j+1) if e==2 else m*comb(primes(q,2),j))
                    for (i,j),v in loss.items() if v)
                summed_mean = mean*(growth1-1)*(N-1)/omega
                hinge = (summed_mean-m*d*(N-1)-occupied+correction)/((N-1)*(1-d))
                second_cost = second*(growth2-1)/(u*(N-1)**2*4*d*(1-d))
                charge = min(c1,hinge,second_cost)
            assert charge >= 0
            cost = up(cost+charge)
            mean, second, coeff = up(mean*growth1), up(second*growth2), next_coeff
        charges.append(cost)
    early = sum(charges)
    d, J = F(8,25), 30
    high = F(0)
    for e in range(stop+1,J+1):
        N = q**e
        u = F(3*N-1,(N-1)**2)/(1-d)
        factor = power_up(1+u,primes(q,e))
        high = up(high+second*(factor-1)/(u*(N-1)**2*4*d*(1-d)))
        second = up(second*factor)
    ratio = F(J+2,J+1)**4/q
    assert F(q**(J+1)*(3*q**(J+1)-1),(q**(J+1)-1)**2)/(1-d) < 5
    tail = 3*second*F((J+1)**4,J**5*q**(J+1))/(1-ratio)
    parts = [ceil(a*10**6) for a in (early,high,tail)]
    print(q,K,parts,sum(parts),flush=True)
    assert sum(parts) < 10**6


if __name__ == "__main__":
    for field_size, params in PARAMETERS.items():
        check(field_size,*params)
