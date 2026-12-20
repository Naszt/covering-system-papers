"""Front bounds with 20 and 30 fixed. Subsequent refinements run separately."""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, prod
import numpy as np
from reciprocal_minimum_cases import caps
from reciprocal_min18_p_projection88 import beta, plans, prices

B_EXCESS = F('0.030933078776')
TAIL_ERR = F('0.002108')
ORDER = [1, 4, 2, 3, 5, 6, 7]


def penalty(coeff):
    return np.array(
        [[coeff[i] if not i & j and ORDER.index(i) > ORDER.index(j) else 0
          for j in range(1, 8)] for i in range(1, 8)],
        dtype=np.int64,
    )


def check_front(
    cap,
    mode,
    limit,
    fix_extra=(),
    omit=0,
    drop_x0=False,
    force_odd_b=None,
    reserve_48_odd=False,
):
    """Exact integer vertex check for raw-row front-end V <= limit."""
    a, b, c = caps(18)
    a, b = list(a), list(b)
    if omit and omit % 4 != 0:
        idx_o = sum(k for k, p in [(1, 3), (2, 5), (4, 7)] if omit % p == 0)
        (b if omit % 2 == 0 else a)[idx_o] -= F(1, omit)
    a, b = tuple(a), tuple(b)
    l = tuple(x / 4 for x in caps(5)[0])
    e = tuple(x - y for x, y in zip(c, l))
    assert min(e) >= 0 and a[0] == b[0] == l[0] == 0

    R, Q = [0] * 8, [0] * 8
    for i in reversed(ORDER):
        R[i] = int(cap - sum(R[j] * (a[j] + 2 * b[j]) for j in ORDER if not j & i))
    for i in reversed(ORDER):
        Q[i] = int(cap - sum(Q[j] * 4 * l[j] + R[j] * (a[j] + 2 * b[j]) for j in ORDER if not j & i))
    assert min(R + Q) >= 0
    for i in ORDER:
        later = [j for j in ORDER if not j & i and ORDER.index(j) > ORDER.index(i)]
        assert R[i] + sum(R[j] * (a[j] + 2 * b[j]) for j in later) <= cap
        assert Q[i] + sum(Q[j] * 4 * l[j] for j in later) + sum(
            R[j] * (a[j] + 2 * b[j]) for j in ORDER if not i & j
        ) <= cap
        assert sum(R[j] * (a[j] + 2 * b[j]) + Q[j] * 4 * l[j] for j in ORDER if not i & j) <= cap

    D = lcm(*(x.denominator for x in a + b + c + l + e))
    D = lcm(D, 907200, *(n for n, _, _ in fix_extra))
    assert 50000 * D * D < 2**63

    def ints(seq):
        return np.array([int(x * D) for x in seq], dtype=np.int64)

    mask = np.array([[int(not i & j) for j in range(8)] for i in range(1, 8)], dtype=np.int64)

    def choices(i):
        h = 2 * int(b[i] * D)
        if i == 1:
            z = 2 * D // 18
            if force_odd_b and force_odd_b[0] == 1:
                z2 = 2 * D // force_odd_b[1]
                return [(z, z2), (h - z2, z2), (z, h - z)]
            return [(z, 0), (h, 0), (z, h - z)]
        if i == 3:
            z = 2 * D // 30
            if mode in ('D1', 'D3', '42_D_odd42'):
                if force_odd_b and force_odd_b[0] == 3:
                    z2 = 2 * D // force_odd_b[1]
                    return [(z, z2), (h - z2, z2), (z, h - z)]
                return [(z, 0), (h, 0), (z, h - z)]
            if mode in ('D2', '42_30out_odd42'):
                return [(0, z), (0, h), (h - z, z)]
        if i == 5:
            z = 2 * D // 42
            if mode in ('D2', 'D3'):
                if force_odd_b and force_odd_b[0] == 5:
                    z2 = 2 * D // force_odd_b[1]
                    return [(z, z2), (h - z2, z2), (z, h - z)]
                return [(z, 0), (h, 0), (z, h - z)]
            if mode == 'D1':
                return [(0, 0), (0, h), (h - z, 0), (h - z, z)]
            if mode in ('42_30out_odd42', '42_D_odd42'):
                return [(0, z), (0, h), (h - z, z)]
        return [(0, 0), (h, 0), (0, h)]

    ys = np.array(list(product(*(choices(i) for i in range(1, 8)))), dtype=np.int64).transpose(2, 0, 1)
    B_pen, C_pen = penalty(R), penalty(Q)
    den = 400 * D * D
    cut = int(den * limit)
    assert cut == den * limit
    best = 0

    yp = np.zeros((4, 7), dtype=np.int64)
    xp = np.zeros((4, 8), dtype=np.int64)
    L = 4 * ints(l[1:])
    E = 4 * ints(e)
    if drop_x0:
        E[0] = 0

    fx = list(fix_extra)
    if omit and omit % 4 == 0:
        idx_o = sum(k for k, p in [(1, 3), (2, 5), (4, 7)] if omit % p == 0)
        fx.append((omit, idx_o, -1))
    for n, i, h in fx:
        assert D % n == 0 and n % 4 == 0 and i == sum(k for k, p in [(1, 3), (2, 5), (4, 7)] if n % p == 0)
        if n % 8 == 0:
            E[i] -= 4 * D // n
            if h >= 0:
                xp[h, i] += 4 * D // n
        else:
            L[i - 1] -= 4 * D // n
            if h >= 0:
                yp[h, i - 1] += 4 * D // n
    has48 = any(n == 48 for n, _, _ in fx)
    res48 = reserve_48_odd and (not has48)
    if res48:
        E[1] -= 4 * D // 48
    assert min(E) >= 0 and min(L) >= 0

    for bits in product(*[range(2) for _ in range(1, 8)]):
        x = ints(a[1:]) * bits
        Z = ys + x
        W = 100 * D - (Z * np.array([R[1:], R[1:]])[:, None, :]) @ mask
        base = 2 * np.sum(Z * (100 * D - np.stack([Z[0] @ B_pen, Z[1] @ B_pen])), axis=(0, 2))
        w4 = W[[0, 1, 0, 1], :, :]
        w_after_yp = w4 - ((yp * Q[1:]) @ mask)[:, None, :]
        fix_val = (
            np.sum(yp[:, None, :] * (w4[:, :, 1:] - (yp @ C_pen)[:, None, :]), axis=(0, 2))
            + np.sum(xp[:, None, :] * w_after_yp, axis=(0, 2))
        )
        ub_y = (np.maximum(0, w4[:, :, 1:].max(axis=0)) * L).sum(axis=1)
        ub_x = (np.maximum(0, w_after_yp.max(axis=0)) * E).sum(axis=1)
        if res48:
            ub_x += np.maximum(0, w_after_yp[1::2, :, 1].max(axis=0)) * (4 * D // 48)
        upper = base + fix_val + ub_y + ub_x
        for idx in np.flatnonzero(upper > max(cut, best)):
            w = w4[:, idx, :]
            opts = [[j for j in range(4) if w[j, i] > 0 and L[i - 1] > 0] + [4] for i in range(1, 8)]
            d = np.array(list(product(*opts)))
            Yf = np.array([d == j for j in range(4)], dtype=np.int64) * L
            Yt = Yf + yp[:, None, :]
            X = w[:, None, :] - (Yt * Q[1:]) @ mask
            val = (
                base[idx]
                + np.sum(Yt * (w[:, None, 1:] - Yt @ C_pen), axis=(0, 2))
                + np.sum(xp[:, None, :] * X, axis=(0, 2))
                + (np.maximum(0, X.max(axis=0)) * E).sum(axis=1)
            )
            if res48:
                val += np.maximum(0, X[1::2, :, 1].max(axis=0)) * (4 * D // 48)
            best = max(best, int(val.max()))
    assert best <= cut, f"{mode} cap={cap} omit={omit} best={F(best, den)} > limit={limit}"
    return F(max(best, cut), den)


def eval_fee(price, fixed_rows, overlap_pairs=(), max_2pow=None, max_3pow=None):
    """Exact Fraction inclusion-exclusion projection fee using p_tail88 plans."""
    max_2pow = max_2pow or {}
    max_3pow = max_3pow or {}

    def calc(b):
        R = []
        for h in range(gcd(b, 32)):
            for j in range(gcd(b, 27)):
                q = F(0)
                active = set()
                for n, k, a in fixed_rows:
                    m2 = max_2pow.get(n, gcd(n, 32))
                    m3 = max_3pow.get(n, gcd(n, 27))
                    if gcd(b, n, 32) > m2:
                        continue
                    if gcd(b, n, 27) > m3:
                        continue
                    if gcd(b, n, 35) > 1:
                        continue
                    if (k - h) % gcd(b, m2) or (a - j) % gcd(b, m3):
                        continue
                    q += F(gcd(b, n), n)
                    active.add(n)
                for n1, n2, L in overlap_pairs:
                    if n1 in active and n2 in active:
                        q -= F(gcd(b, L), L)
                R.append(max(F(0), q))
        return min(R)

    fee = F(0)
    T = (5, 3, 2, 1)
    ps = (2, 3, 5, 7)
    for v in product(*(range(t + 1) for t in T)):
        b = prod(p**i for p, i in zip(ps, v))
        w = prod(F(p, p - 1) if i == j else F(1) for p, i, j in zip(ps, v, T)) / b
        r = calc(b)
        if b == 1:
            r = F('.7059')
        if b == 2:
            r = F('.4118')
        bonus = sum(F(1, p) for p in (3, 5, 7) if all(b % q for q in ps if q < p))
        fee += w * price(r, bonus)
    return fee


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert sum(t for t, _, _ in plans) == 10**8 and beta == F(22, 25)
    assert beta > (1 - beta) * F('7.33')
    price = prices()
    lim0 = F(7059, 10000)

    # 1. Odd-parity 42 completely ruled out when 24 in parity 0 (h=0) and 20 in h=1.
    fx_even24 = [(20, 2, 1), (24, 1, 0)]
    check_front(995, '42_30out_odd42', lim0, fix_extra=fx_even24)
    check_front(995, '42_D_odd42', lim0, fix_extra=fx_even24)
    print("[1/4] Odd-parity 42 ruled out (42_30out_odd42, 42_D_odd42 <= 0.7059).")

    # 2. CASE 24 (24 in h=3, 48 not in parity 0): D1 and D2 ruled out.
    fx_odd24 = [(20, 2, 1), (24, 1, 3)]
    check_front(995, 'D2', lim0, fix_extra=fx_odd24, reserve_48_odd=True)
    # In D1: if 56 present => 56 in 3_b (mod 8 != 24) => X_0 dropped (alpha >= 1/9 > 1/9.95 everywhere);
    # if 56 absent => omit 56.
    check_front(995, 'D1', lim0, fix_extra=fx_odd24 + [(56, 4, 3)], drop_x0=True, reserve_48_odd=True)
    check_front(995, 'D1', lim0, fix_extra=fx_odd24, omit=56, reserve_48_odd=True)
    print("[2/4] CASE 24 subcases D1 and D2 ruled out (<= 0.7059).")

    # 3. D3 rigidity: 36 forced into parity 0; 40 forced into parity 1.
    # Checked for both 56-present (drop_x0=True) and 56-absent.
    for tag, fx_sub, dx0 in [
        ("56in", fx_odd24 + [(56, 4, 3)], True),
        ("56out", fx_odd24 + [(56, 4, -1)], False),
    ]:
        check_front(995, 'D3', lim0, fix_extra=fx_sub, omit=36, drop_x0=dx0, reserve_48_odd=True)
        check_front(995, 'D3', lim0, fix_extra=fx_sub + [(36, 1, 1)], drop_x0=dx0, reserve_48_odd=True)
        check_front(995, 'D3', lim0, fix_extra=fx_sub + [(36, 1, 3)], drop_x0=dx0, reserve_48_odd=True)
        check_front(995, 'D3', lim0, fix_extra=fx_sub, omit=40, drop_x0=dx0, reserve_48_odd=True)
        check_front(995, 'D3', lim0, fix_extra=fx_sub + [(40, 2, 0)], drop_x0=dx0, reserve_48_odd=True)
        check_front(995, 'D3', lim0, fix_extra=fx_sub + [(40, 2, 2)], drop_x0=dx0, reserve_48_odd=True)
    print("[3/4] D3 rigidity verified (36 forced even; 40 forced odd).")

    # 4. D3 Case IIa (56 absent, 40 in h=3 => 40 in 3_b => X_0 dropped at BOTH 995 and 833,
    #    since even X_0 hits 18 U 30 U 42 with alpha = 1/9 + 1/15 + 1/21 = 71/315 > 1/8.33,
    #    h=1 hits 20 with 1/5, 3_a hits 24 with 1/3, 3_b hits 40 with 1/5).
    fx_IIa = fx_odd24 + [(56, 4, -1), (40, 2, 3)]
    check_front(995, 'D3', lim0, fix_extra=fx_IIa, omit=48, drop_x0=True, reserve_48_odd=True)
    check_front(995, 'D3', lim0, fix_extra=fx_IIa + [(48, 1, 1)], drop_x0=True, reserve_48_odd=True)
    v733_IIa = F(361069, 504000)
    check_front(833, 'D3', v733_IIa, fix_extra=fx_IIa, drop_x0=True, reserve_48_odd=True)
    rows_IIa = [(18, 0, 0), (30, 0, 1), (42, 0, 2), (36, 0, 3),
                (20, 1, 0), (24, 3, 1), (48, 3, 2), (40, 7, 0)]
    fee_IIa = eval_fee(price, rows_IIa, max_2pow={36: 2})
    bound_IIa = ((1 - beta) * (1 - v733_IIa) - fee_IIa - TAIL_ERR) / beta
    assert bound_IIa > F('0.03118') > B_EXCESS
    print(f"[4/4] D3 Case IIa ruled out (8 rows, fee={float(fee_IIa):.6f}, S > {float(1 + bound_IIa):.6f} > B).")

    # The remaining projections use the corrected depth and residue tests
    # d3_with56, d3_no32_repair and d3_iia_trits in the positions stage.

if __name__ == '__main__':
    main()
