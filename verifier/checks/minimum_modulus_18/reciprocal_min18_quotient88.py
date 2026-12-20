"""Selected early rows on Q=21600 using the certified beta=22/25 tail (p_tail88).

Derived from reciprocal_min18_quotient.py without modifying the original script.
Reuses certified beta=22/25 tail bound (M + E_over + E_inf < 0.002108) and
second-divisor credit eta(b) from reciprocal_min18_p_tail88.py / p_projection88.py.

Improves the finite-quotient certificate of #minimum-18-quotient from:
  - 57 rows (max 882): S > 1.030973 -> S > 1.031259 (gap > 0.000287, >8x larger)
  - 70 rows (max 640): S > 1.030945 -> S > 1.031221
  - NEW 48-row certificate (K57[:48], max 432): S > 1.030982 > B
  - NEW 50-row prefix certificate (first 50 rows of extremal tree, max 360): S > 1.030964 > B
"""
from fractions import Fraction as F
from math import gcd, lcm, prod
from reciprocal_min18_p_projection88 import A, beta, plans, prices
from reciprocal_min18_packing import residues
from reciprocal_min18_quotient import K as K57, Q

PRIMES = (2, 3, 5, 7)
B_EXCESS = F('0.030933078776')
TAIL_ERR = F('0.002108')


def smooth(n):
    for p in PRIMES:
        while n % p == 0:
            n //= p
    return n == 1


def eta(b):
    return sum(F(1, p) for p in (3, 5, 7) if all(b % q for q in PRIMES if q < p))


def groups():
    for d in range(1, Q + 1):
        if Q % d:
            continue
        mass = F(1, d) * prod(F(p, p - 1) for p in PRIMES if (Q // d) % p)
        for z in range(1, 8):
            if gcd(z, Q // d) == 1:
                yield (d, z), F(1, d * z), eta(d * z)
                mass -= F(1, d * z)
        # Conservative lower bound eta(b) >= 0 on the z >= 8 remainder.
        yield (d, 8), mass, F(0)


def verify(price, all_g, rows, lower):
    D = lcm(*rows)
    f = [0] * Q
    for m, a in rows.items():
        assert m >= 18 and smooth(m)
        d = gcd(m, Q)
        for x in range(a % d, Q, d):
            f[x] += D // m * d
    c = sum(F(1, m) for m in rows)
    assert min(f) >= 0 and max(f) <= D and sum(f) == D * Q * c
    rem = {k: m for k, m, _ in all_g}
    for n in list(rows) + [i for i in range(1, 18) if smooth(i)]:
        d = gcd(n, Q)
        rem[d, min(n // d, 8)] -= F(1, n)
    assert min(rem.values()) >= 0
    table = {z: [max(0, D - z * (D - t)) for t in f] for z in range(1, 8)}
    table[8] = [D if t == D else 0 for t in f]
    fee = extra = F(0)
    for (d, z), mass, bon in all_g:
        q = F(min(sum(table[z][a::d]) for a in range(d)), D * (Q // d))
        fee += mass * price(q, bon)
        extra += rem[d, z] * max(F(0), 1 - beta - q)
    bound = (1 - beta) * (1 - c) - fee - extra - TAIL_ERR
    gap = bound - beta * B_EXCESS
    print(f"N={len(rows):3d}, max={max(rows):4d}, c={float(c):.6f} | "
          f"fee={float(fee):.6f}, extra={float(extra):.6f}, S={float(1 + bound / beta):.6f}, gap={float(gap):.6f}")
    assert bound > beta * (F(lower) - 1) and gap > 0
    return fee, extra, gap


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert sum(t for t, _, _ in plans) == 10**8 and beta == F(22, 25)
    price = prices()
    all_g = list(groups())
    assert sum(m for _, m, _ in all_g) == A

    pairs = sorted((m, a) for a, m in residues(10) if m < 2048)
    ref = dict(pairs)
    assert len(ref) == len(pairs)

    # 1. New 48-row certificate (max 432)
    K48 = K57[:48]
    assert len(K48) == 48 and max(K48) == 432
    fee48, extra48, gap48 = verify(price, all_g, {m: ref[m] for m in K48}, '1.030981')
    assert fee48 < F('.002229') and extra48 < F('.017724') and gap48 > F('.000042')

    # 2. New 50-row prefix certificate (max 360)
    assert pairs[49][0] == 360 < pairs[50][0]
    fee50, extra50, gap50 = verify(price, all_g, dict(pairs[:50]), '1.030963')
    assert fee50 < F('.002245') and extra50 < F('.016606') and gap50 > F('.000026')

    # 3. Improved K57 certificate (S > 1.031259, gap > 0.000287)
    fee57, extra57, gap57 = verify(price, all_g, {m: ref[m] for m in K57}, '1.031258')
    assert fee57 < F('.001985') and extra57 < F('.016007') and gap57 > F('.000286')

    # 4. Improved 70-row prefix (max 640) and 100-row prefix (max 1215)
    verify(price, all_g, dict(pairs[:70]), '1.031220')
    verify(price, all_g, dict(pairs[:100]), '1.031453')
    print("ALL ASSERTIONS PASSED.")


if __name__ == '__main__':
    main()
