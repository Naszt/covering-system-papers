"""Section 8. Integer/rational bounds for distinct polynomial covers.
Adapted from verify_degree_credits.py with a common comparison for q=3.
"""
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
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

def run(q, k, cut, ds, tol, b, verbose=False):
    """Keep degree >=k through degree b, then allow degree k-1."""
    assert cut <= b and 0 < cut and (max(ds) <= 50) and (min(ds) > 0)
    M = H = F(1)
    hist = {(1, 1): P}
    flat = {(1, 0): P}
    total = F(0)
    for e in range(1, 31):
        N = q ** e
        n = prime(q, e)
        d = F(0) if e <= cut else F(ds[e - cut - 1] if e <= cut + len(ds) else 32, 100)
        w = 1 / (1 - d)
        a = w * F(3 * N - 1, (N - 1) ** 2)
        g2 = powbound(1 + a, n)
        if e <= cut + len(ds):
            g = powbound(1 + w / (N - 1), n)
            L = min(24, depth(N, tol + 1))
            # Each credit is monotone, so independent lower approximations suffice.
            hist, loss = step(hist, q, e, k - int(e > b), cut, d, 10 ** (22 - tol), L)
            flat, credit = step(flat, q, e, 0, cut, d, 10 ** 5, max(2, depth(N, 18)))
            loss += credit
            if not d:
                M = up(M * g)
                if e == cut:
                    A = [F(1)] + [F(0)] * (k - 1)
                    for j in range(1, cut + 1):
                        B = [comb(prime(q, j) + i - 1, i) * F(1, q ** (j * i)) for i in range((k - 1) // j + 1)]
                        A = [sum((A[l - j * i] * B[i] for i in range(l // j + 1))) for l in range(k)]
                    total = up(M - sum(A))
            else:
                c = M * (g - 1) - w * loss / (N - 1)
                assert c >= 0
                total += up(min(c, H * (g2 - 1) / a / (N - 1) ** 2 / (4 * d * (1 - d))))
                M = up(M * g)
            if verbose:
                print(e, len(hist), ceil(total * 10 ** 9), flush=True)
        else:
            total += up(H * (g2 - 1) / a / (N - 1) ** 2 / (4 * d * (1 - d)))
        H = up(H * g2)
    total += 3 * H * F(31 ** 4, 30 ** 5 * q ** 31) / (1 - F(32, 31) ** 4 / q)
    print(q, k, cut, b, tol, ceil(total * 10 ** 9), flush=True)
    return total

def check(q, k, cut, ds, tol, b, bound, count):
    fee = run(q, k, cut, ds, tol, b)
    assert ceil(fee * 10**9) == bound
    # Maximum density multiplier, allowing even repeated factors to pay again.
    cap = [F(1)]
    for i in range(1, k):
        cap.append(max(cap[i-e] * (F(100, 100-ds[e-cut-1]) if e>cut else 1)
                       for e in range(1, min(i,b)+1)))
    need = ceil((1-F(bound, 10**9))*q**(k-1)/cap[-1])
    print("cap", cap[-1], "required", need, flush=True)
    assert need == count and fee < 1

if __name__ == "__main__":
    s = [3, 9, 18, 26, 32, 36, 39] + [40]*12
    check(3, 9, 3, [18, 26, 33, 36, 38, 39, 38, 36, 34]+[36]*6, 11, 5, 947589382, 232)
    check(4, 6, 2, [21, 30, 35, 38]+[38]*10, 10, 2, 928536044, 74)
    check(5, 4, 1, [17, 29, 35, 37]+[38]*10, 10, 2, 964055746, 4)
    check(2, 20, 5, s, 9, 11, 986313136, 3611)
    check(2, 20, 5, s, 9, 9, 994739872, 1511)
