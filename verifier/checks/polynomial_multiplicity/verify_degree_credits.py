"""Integer/rational upper bounds for distinct polynomial covers. Run without -O."""
from fractions import Fraction as F
from math import ceil, floor, comb
from collections import defaultdict
from functools import cache
P = 10 ** 22
S = 10 ** 34
BITS = 32

def up(x):
    return F(ceil(x * S), S)

def powbound(x, n, upper=True):
    a = F(1)

    def rnd(x):
        return F((ceil if upper else floor)(x * S), S)
    while n:
        if n & 1:
            a = rnd(a * x)
        x = rnd(x * x)
        n //= 2
    return a

@cache
def prime(q, e):
    return (q ** e - sum((j * prime(q, j) for j in range(1, e) if e % j == 0))) // e

def extend(h, e, N, y, mask, drop):
    """Convolve with min(Y,y) given Y>0. Each base-2^32 digit counts divisors."""
    g = defaultdict(int)
    den = N ** (y - 1)
    for j in range(1, y + 1):
        c = 1 if j == y else (N - 1) * N ** (y - j - 1)
        val = sum((1 << BITS * e * i for i in range(j + 1))) & mask
        for (v, a), w in h.items():
            mass = w * c // den
            if mass >= drop:
                if v * (j + 1) >= 1 << BITS:
                    continue
                g[v * (j + 1), a * val & mask] += mass
    return g

def step(hist, q, e, k, cut, d, drop, L):
    """Lower sums over one degree. k=0 computes the scalar min(D,T) alone."""
    N = q ** e
    n = prime(q, e)
    p = 1 / (1 - d) / N
    h = max(0, k - max(cut + 1, e))
    mask = (1 << BITS * h) - 1
    w = defaultdict(int)
    for (v, a), x in hist.items():
        w[v, a & mask] += x
    a = powbound(1 - p, n, False)
    pk = []
    for j in range(min(n, 18) + 1):
        pk.append(floor(P * a))
        a *= F(n - j, j + 1) * p / (1 - p)
    # Sum of probabilities at all positions before adding a prime.
    visits = [floor(sum(pk[j + 1:]) / p) for j in range(len(pk))]
    out = defaultdict(int)
    loss = 0
    # Round T+gamma down and the subtracted T up.
    co = [floor(P * (1 - F(1, N ** ((k - 1 - i) // e)))) for i in range(h)]
    base = floor(d * (N - 1) * P)

    @cache
    def thresh(a):
        return base + sum((c * (a >> BITS * i & (1 << BITS) - 1) for i, c in enumerate(co)))
    for j, mass in enumerate(pk):
        if not w:
            break
        subtotal = 0
        for (v, a), x in w.items():
            y = x * mass // P
            if y >= drop:
                out[v, a] += y
            if d:
                subtotal += x * max(0, min(P * v, thresh(a)) - (min(P * v, base + 1) if k else 0))
        loss += visits[j] * subtotal
        if not visits[j]:
            break
        w = extend(w, e, N, L, mask, max(drop, drop * P // max(1, pk[j + 1])))
    return (out, F(loss, P ** 3))

def depth(N, t):
    l = 1
    while N ** l < 10 ** t:
        l += 1
    return l
