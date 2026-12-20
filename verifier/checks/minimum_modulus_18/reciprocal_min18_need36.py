"""Exact integer/Fraction proof that modulus 36 MUST appear and lie in parity 0.

Derived from reciprocal_min18_sharp.py and reciprocal_min18_with20_prune.py
without modifying any original files. Reuses certified beta=22/25 tail bound
(M + E_over + E_inf < 0.002108) from reciprocal_min18_p_tail88.py and
V_{8.95} > 0.7059 from #minimum-18-without20.

Theorem: In any finite integer covering system with distinct moduli >= 18
(arbitrary primes and powers) and reciprocal sum S <= B = 1.030933078776
(shifted so 18 is in parity 0), modulus 36 MUST appear and MUST lie in
parity 0 (the parity of 18). Combined with earlier results, ALL FIVE moduli
18, 20, 24, 30, 36 are globally mandatory.

Proof structure (covering all 4 remaining global branches from #minimum-18-with20-prune):
1. D3 Case IIb (24 in parity 1): already verified in reciprocal_min18_with20_prune.py
   (omit 36, 36 in h=1, 36 in h=3 all <= 7059/10000).
2. 42_30out_miss42: omit 36, 36 in h=1, 36 in h=3 all <= 7059/10000.
3. 42_D_miss42: omit 36, 36 in h=1, 36 in h=3 all <= 7059/10000.
4. case 30 (18, 24, 42 in parity 0 distinct mod 3; 20 in h=1; 30 in parity 1):
   - 36 in h=1: <= 7059/10000.
   - omit 36: V_{7.33} <= 25643/36000; cap=995 locks {40,45,48,50,54,70,80,84,90,96,100,150}
     and forces 48, 54, 84, 96 into parity 0; all allowed position combinations of
     (40, 80, 100 in {h=1,h=3}; 45 in {mod9=6, mod3=2}; 90 in {odd, even_mod9=6})
     give S > 1.03109 > B!
   - 36 in h=3: V_{7.33} <= 311387/432000; Round 0 (cap=995) locks {40,48,50,54,80,84,96,100}
     with 40, 80, 100 in h=1, 48, 54 in parity 0 => Round 0 fee forces V_{7.33} > 0.7145;
     Round 1 (cap=833, thresh 7145/10000) locks {45, 70, 75, 90, 150} and forces 84, 96
     into parity 0; all allowed position combinations give S > 1.0310 > B!
"""
from fractions import Fraction as F
from itertools import product
from math import lcm
import numpy as np
from reciprocal_minimum_cases import caps
from reciprocal_min18_p_projection88 import beta, plans, prices
from reciprocal_min18_with20_prune import B_EXCESS, ORDER, TAIL_ERR, eval_fee, penalty


def check_branch(cap, tag, limit, omit=0, fix_extra=(), force_odd_b=None):
    """Exact integer vertex check for case30, 42_30out_miss42, 42_D_miss42."""
    a, b, c = caps(18)
    a, b = list(a), list(b)
    if 'miss42' in tag:
        b[5] -= F(1, 42)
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

    D = lcm(*(x.denominator for x in a + b + c + l + e), 907200)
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
            if tag == 'case30':
                bp = D // 24
                return [(0, z), (0, h), (h - z, z), (bp, z), (bp, h - bp)]
            if tag == '42_30out_miss42':
                return [(0, z), (0, h), (h - z, z)]
            return [(z, 0), (h, 0), (z, h - z)]
        if i == 5:
            if tag == 'case30':
                z = 2 * D // 42
                if force_odd_b and force_odd_b[0] == 5:
                    z2 = 2 * D // force_odd_b[1]
                    return [(z, z2), (h - z2, z2), (z, h - z)]
                return [(z, 0), (h, 0), (z, h - z)]
            if tag == '42_D_miss42':
                bp = D // 36
                res = [(0, 0), (0, h), (h, 0)]
                if bp < h:
                    res += [(bp, 0), (bp, h - bp)]
                return res
            return [(0, 0), (h, 0), (0, h)]
        return [(0, 0), (h, 0), (0, h)]

    ys = np.array(list(product(*(choices(i) for i in range(1, 8)))), dtype=np.int64).transpose(2, 0, 1)
    rr = R.copy()
    focus = 3 if tag == 'case30' else (5 if tag == '42_D_miss42' else 0)
    if focus:
        rr[focus] = 0
    B_pen, C_pen = penalty(R), penalty(Q)
    den = 400 * D * D
    cut = int(den * limit)
    assert cut == den * limit
    best = 0

    yp = np.zeros((4, 7), dtype=np.int64)
    xp = np.zeros((4, 8), dtype=np.int64)
    L = 4 * ints(l[1:])
    E = 4 * ints(e)
    fx = [(20, 2, 1), (24, 1, 0)] + list(fix_extra)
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
    assert min(E) >= 0 and min(L) >= 0

    bit_ranges = [range(2) for _ in range(1, 8)]
    if focus:
        bit_ranges[focus - 1] = range(3)
    for bits in product(*bit_ranges):
        x = ints(a[1:]) * bits
        if focus and bits[focus - 1] > 0:
            bp = D // (24 if focus == 3 else 36)
            x[focus - 1] = bp if bits[focus - 1] == 2 else int(D * a[focus])
        Z = ys + x
        W = 100 * D - (Z * np.array([rr[1:], R[1:]])[:, None, :]) @ mask
        base = 2 * np.sum(Z * (100 * D - np.stack([Z[0] @ penalty(rr), Z[1] @ B_pen])), axis=(0, 2))
        if tag == 'case30':
            y03 = ys[0, :, 2]
            v3_ge2_cap = min(int(x[2]), D // 24) + np.minimum(y03, D // 24)
            v3_eq1 = np.maximum(0, Z[0, :, 2] - v3_ge2_cap)
            base = base - 4 * cap * D * v3_eq1 // 14
        elif tag == '42_D_miss42':
            y05 = ys[0, :, 4]
            v3_ge2_cap = min(int(x[4]), D // 36) + np.minimum(y05, D // 36)
            v3_eq1 = np.maximum(0, Z[0, :, 4] - v3_ge2_cap)
            base = base - 4 * cap * D * v3_eq1 // 10
        w4 = W[[0, 1, 0, 1], :, :]
        w_after_yp = w4 - ((yp * Q[1:]) @ mask)[:, None, :]
        fix_val = (
            np.sum(yp[:, None, :] * (w4[:, :, 1:] - (yp @ C_pen)[:, None, :]), axis=(0, 2))
            + np.sum(xp[:, None, :] * w_after_yp, axis=(0, 2))
        )
        upper = (
            base
            + fix_val
            + (np.maximum(0, w4[:, :, 1:].max(axis=0)) * L).sum(axis=1)
            + (np.maximum(0, w_after_yp.max(axis=0)) * E).sum(axis=1)
        )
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
            best = max(best, int(val.max()))
    assert best <= cut, f"{tag} cap={cap} omit={omit} best={F(best, den)} > limit={limit}"
    return F(max(best, cut), den)


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert sum(t for t, _, _ in plans) == 10**8 and beta == F(22, 25)
    assert beta > (1 - beta) * F('7.33')
    price = prices()
    lim0 = F(7059, 10000)

    # 1. 42_30out_miss42 and 42_D_miss42: 36 absent or in odd parity <= 0.7059.
    for tag in ('42_30out_miss42', '42_D_miss42'):
        check_branch(995, tag, lim0, omit=36)
        check_branch(995, tag, lim0, fix_extra=[(36, 1, 1)])
        check_branch(995, tag, lim0, fix_extra=[(36, 1, 3)])
    check_branch(995, 'case30', lim0, fix_extra=[(36, 1, 1)])
    print("[1/3] 42_30out_miss42, 42_D_miss42 (all 36-out), and case30 (36 in h=1) <= 0.7059.")

    # 2. case 30 with 36 absent:
    fx_no36 = [(36, 1, -1)]
    v_no36 = F(25643, 36000)
    check_branch(833, 'case30', v_no36, fix_extra=fx_no36)
    for m in (40, 45, 48, 50, 54, 70, 80, 84, 90, 96, 100, 150):
        check_branch(995, 'case30', lim0, omit=m, fix_extra=fx_no36)
    # Forced even parity for 48, 54, 84, 96:
    for n, i in ((48, 1), (84, 5), (96, 1)):
        check_branch(995, 'case30', lim0, fix_extra=fx_no36 + [(n, i, 1)])
        check_branch(995, 'case30', lim0, fix_extra=fx_no36 + [(n, i, 3)])
    check_branch(995, 'case30', lim0, fix_extra=fx_no36, force_odd_b=(1, 54))
    # Exhaust all allowed combinations:
    #   40, 80, 100 each in {h=1, h=3} (even blocked by 18 U 24 U 42: alpha=143/504 > 1/8.33)
    #   45 in {mod9=6, mod3=2} (mod3=1 blocked by 24: 1/8; mod9=0,3 blocked by 18,54)
    #   90 in {odd, even_mod9=6} (even mod3=1 blocked by 24; even mod3=2 blocked by 42; mod9=0,3 blocked by 18,54)
    worst_no36 = F(1)
    for h40, h80, h100 in product((1, 3), repeat=3):
        for a45 in (6, 2):
            for p90 in ('odd', 'even6'):
                rows = [
                    (18, 0, 0), (24, 0, 1), (42, 0, 2), (48, 4, 1), (54, 0, 3), (96, 12, 1), (84, 0, 2),
                    (20, 1, 0), (40, h40, 0), (80, h80, 0), (100, h100, 0),
                    (30, 1, 0), (50, 1, 0), (70, 1, 0), (150, 1, 0),
                    (45, 0, a45),
                ]
                m2 = {40: 4, 80: 4, 48: 8, 96: 16, 84: 2}
                m3 = {30: 1, 150: 1, 84: 3}
                ov = [(45, 42, 630), (45, 84, 1260)] if a45 == 2 else []
                if p90 == 'odd':
                    rows.append((90, 1, 0)); m3[90] = 1
                else:
                    rows.append((90, 0, 6)); m3[90] = 9
                    if a45 == 6:
                        ov.append((45, 90, 90)) # impossible (45|90), subtracted conservatively
                fee = eval_fee(price, rows, overlap_pairs=ov, max_2pow=m2, max_3pow=m3)
                b = ((1 - beta) * (1 - v_no36) - fee - TAIL_ERR) / beta
                assert b > B_EXCESS, f"no36 combo {(h40,h80,h100,a45,p90)}: S={float(1+b):.6f}"
                if b < worst_no36:
                    worst_no36 = b
    print(f"[2/3] case 30 (omit 36) ruled out across all 32 combinations: worst S > {float(1 + worst_no36):.6f} > B.")

    # 3. case 30 with 36 in h=3:
    fx_h3 = [(36, 1, 3)]
    v_h3 = F(311387, 432000)
    check_branch(833, 'case30', v_h3, fix_extra=fx_h3)
    # Round 0 (cap=995): lock {40, 48, 50, 54, 80, 84, 96, 100} and force 40 in h=1, 48,54 even:
    for m in (40, 48, 50, 54, 80, 84, 96, 100):
        check_branch(995, 'case30', lim0, omit=m, fix_extra=fx_h3)
    check_branch(995, 'case30', lim0, fix_extra=fx_h3 + [(40, 2, 3)])
    check_branch(995, 'case30', lim0, fix_extra=fx_h3 + [(48, 1, 1)])
    check_branch(995, 'case30', lim0, fix_extra=fx_h3 + [(48, 1, 3)])
    check_branch(995, 'case30', lim0, fix_extra=fx_h3, force_odd_b=(1, 54))

    # Round 0 fee: worst case over h80, h100 in {1, 3} (even blocked by 18 U 24 U 42):
    fee_h3_r0 = F(0)
    for h80, h100 in product((1, 3), repeat=2):
        rows_h3_r0 = [
            (18, 0, 0), (24, 0, 1), (42, 0, 2), (48, 4, 1), (54, 0, 3),
            (20, 1, 0), (40, 1, 0), (80, h80, 0), (100, h100, 0),
            (30, 1, 0), (50, 1, 0), (36, 3, 0),
        ]
        f_tmp = eval_fee(price, rows_h3_r0, max_2pow={40: 4, 80: 4, 48: 8}, max_3pow={30: 1, 36: 3})
        if f_tmp > fee_h3_r0:
            fee_h3_r0 = f_tmp
    v_lb0 = 1 - (beta * B_EXCESS + fee_h3_r0 + TAIL_ERR) / (1 - beta)
    lim1 = F(int(v_lb0 * 10000), 10000)
    assert v_lb0 > lim1

    # Round 1a (cap=833, thresh lim1 ~ 0.7135): lock {70, 90} and verify 72 is MUST at cap=995 (already locked!):
    check_branch(995, 'case30', lim0, omit=72, fix_extra=fx_h3)
    for m in (70, 90):
        check_branch(833, 'case30', lim1, omit=m, fix_extra=fx_h3)

    # Round 1a fee (with 70, 90, 72; worst over h80,h100 in {1,3}, p90 in {odd,even6}, p72 in {even_h2, even6, h3}):
    fee_h3_r1a = F(0)
    for h80, h100 in product((1, 3), repeat=2):
        for p90 in ('odd', 'even6'):
            for r72, m2_72, m3_72 in (((72, 2, 1), 4, 3), ((72, 0, 6), 2, 9), ((72, 3, 1), 4, 3)):
                rows_r1a = [
                    (18, 0, 0), (24, 0, 1), (42, 0, 2), (48, 4, 1), (54, 0, 3),
                    (20, 1, 0), (40, 1, 0), (80, h80, 0), (100, h100, 0),
                    (30, 1, 0), (50, 1, 0), (70, 1, 0), (36, 3, 0), r72,
                ]
                m2_r1a = {40: 4, 80: 4, 48: 8, 72: m2_72}
                m3_r1a = {30: 1, 36: 3, 72: m3_72}
                ov_r1a = []
                if p90 == 'odd':
                    rows_r1a.append((90, 1, 0)); m3_r1a[90] = 1
                else:
                    rows_r1a.append((90, 0, 6)); m3_r1a[90] = 9
                    if r72 == (72, 0, 6):
                        ov_r1a.append((72, 90, 360))
                f_tmp = eval_fee(price, rows_r1a, overlap_pairs=ov_r1a, max_2pow=m2_r1a, max_3pow=m3_r1a)
                if f_tmp > fee_h3_r1a:
                    fee_h3_r1a = f_tmp
    v_lb1 = 1 - (beta * B_EXCESS + fee_h3_r1a + TAIL_ERR) / (1 - beta)
    lim2 = F(int(v_lb1 * 10000), 10000)
    assert v_lb1 > lim2

    # Round 1b (cap=833, thresh lim2 = 0.7149): lock 45 and force 96 into parity 0!
    check_branch(833, 'case30', lim2, omit=45, fix_extra=fx_h3)
    check_branch(833, 'case30', lim2, fix_extra=fx_h3 + [(96, 1, 1)])
    check_branch(833, 'case30', lim2, fix_extra=fx_h3 + [(96, 1, 3)])

    # Round 1b fee (now with 45 and 96 locked!) -> v_lb2 > 0.7185 (locks 75, 150 and 84 even!):
    fee_h3_r1b = F(0)
    for h80, h100 in product((1, 3), repeat=2):
        for a36 in (0, 1, 2):
            for a45 in (6, 2):
                for p90 in ('odd', 'even6'):
                    rows_r1b = [
                        (18, 0, 0), (24, 0, 1), (42, 0, 2), (48, 4, 1), (54, 0, 3), (96, 12, 1),
                        (20, 1, 0), (40, 1, 0), (80, h80, 0), (100, h100, 0),
                        (30, 1, 0), (50, 1, 0), (70, 1, 0), (36, 3, a36), (45, 0, a45),
                    ]
                    m2_r1b = {40: 4, 80: 4, 48: 8, 96: 16}
                    m3_r1b = {30: 1, 36: 3}
                    ov_r1b = [(45, 42, 630)] if a45 == 2 else []
                    if h80 == 3: ov_r1b.append((80, 36, 720))
                    if h100 == 3: ov_r1b.append((100, 36, 900))
                    if (a36 == 2 and a45 == 2) or (a36 == 0 and a45 == 6):
                        ov_r1b.append((45, 36, 180))
                    if p90 == 'odd':
                        rows_r1b.append((90, 1, 0)); m3_r1b[90] = 1
                    else:
                        rows_r1b.append((90, 0, 6)); m3_r1b[90] = 9
                        if a45 == 6: ov_r1b.append((45, 90, 90))
                    f_tmp = eval_fee(price, rows_r1b, overlap_pairs=ov_r1b, max_2pow=m2_r1b, max_3pow=m3_r1b)
                    if f_tmp > fee_h3_r1b:
                        fee_h3_r1b = f_tmp
    v_lb2 = 1 - (beta * B_EXCESS + fee_h3_r1b + TAIL_ERR) / (1 - beta)
    lim3 = F(int(v_lb2 * 10000), 10000)
    assert v_lb2 > lim3

    # Round 1c (cap=833, thresh lim3 ~ 0.7158): lock {60, 75, 105, 120, 126, 140, 144, 150, 160, 162, 168}
    # and check forced parity / lower V_733 when placed in h=3!
    for m in (60, 75, 105, 120, 126, 140, 144, 150, 160, 162, 168):
        check_branch(833, 'case30', lim3, omit=m, fix_extra=fx_h3)
    check_branch(833, 'case30', lim3, fix_extra=fx_h3, force_odd_b=(5, 126))
    check_branch(833, 'case30', lim3, fix_extra=fx_h3, force_odd_b=(1, 162))
    for n, i in ((72, 1), (84, 5), (144, 1), (168, 5)):
        check_branch(833, 'case30', lim3, fix_extra=fx_h3 + [(n, i, 1)])
    # Check exact lower V_733 whenever ANY of {72, 84, 144, 168} lies in h=3:
    v_h3_low = F(719, 1000)
    for n, i in ((72, 1), (84, 5), (144, 1), (168, 5)):
        check_branch(833, 'case30', v_h3_low, fix_extra=fx_h3 + [(n, i, 3)])

    # Unified Round 2 closure:
    # For each of {72, 84, 144, 168}, either it lies in parity 0 or in h=3.
    # If >=1 of them lies in h=3, then V_733 <= v_h3_low = 0.719, and even skipping all h=3 ones
    # while keeping the remaining ones (Wait: if >=2 lie in h=3, V_733 is even lower; to be 100%
    # airtight without assuming how many lie in h=3, we branch on each of (72, 84, 144, 168) in {even, h3}
    # and when one lies in h=3 we simply omit it from rows (conservative!) except we keep 72 if even!).
    # Wait: first check the worst case when V_733 <= 0.719 with 1 of {72,84,144,168} omitted, and if >=2 in h=3:
    # Even simpler: check V_733 <= 716/1000 whenever ANY PAIR of {72, 84, 144, 168} lies in h=3!
    # At V_733 <= 716/1000, omitting ALL FOUR gives S > 1.03115 > B!
    v_h3_pair = F(716, 1000)
    four = ((72, 1), (84, 5), (144, 1), (168, 5))
    for idx1 in range(4):
        for idx2 in range(idx1 + 1, 4):
            n1, i1 = four[idx1]
            n2, i2 = four[idx2]
            check_branch(833, 'case30', v_h3_pair, fix_extra=fx_h3 + [(n1, i1, 3), (n2, i2, 3)])

    # Now we only have 5 cases for {72, 84, 144, 168}:
    #   case 'all_even': all 4 in even, V_733 <= v_h3
    #   case 'one_h3' (skip in {72, 84, 144, 168}): 3 in even, V_733 <= v_h3_low = 0.719
    #   case 'two_h3': 0 in even (omit all 4 conservatively!), V_733 <= v_h3_pair = 0.716!
    worst_h3 = F(1)
    for h80, h100 in product((1, 3), repeat=2):
        for a36 in (0, 1, 2):
            for a45 in (6, 2):
                for p90 in ('odd', 'even6'):
                    if p90 == 'even6' and a45 == 6:
                        continue
                    for h60, h120, h140, h160 in product((1, 3), repeat=4):
                        for mode4 in ('all_even', 72, 84, 144, 168, 'two_h3'):
                            v_cur = v_h3 if mode4 == 'all_even' else (v_h3_pair if mode4 == 'two_h3' else v_h3_low)
                            r72_opts = [((72, 2, 1), 4, 3), ((72, 0, 6), 2, 9)] if mode4 not in (72, 'two_h3') else [(None, 0, 0)]
                            for r72, m2_72, m3_72 in r72_opts:
                                if r72 == (72, 0, 6) and a45 == 6:
                                    continue
                                rows = [
                                    (18, 0, 0), (24, 0, 1), (42, 0, 2), (48, 4, 1), (54, 0, 3), (96, 12, 1),
                                    (126, 0, 2), (162, 0, 3),
                                    (20, 1, 0), (40, 1, 0), (60, h60, 0), (80, h80, 0), (100, h100, 0),
                                    (120, h120, 0), (140, h140, 0), (160, h160, 0),
                                    (30, 1, 0), (50, 1, 0), (70, 1, 0), (150, 1, 0),
                                    (36, 3, a36), (45, 0, a45), (75, 0, 2), (105, 0, 2),
                                ]
                                m2 = {40: 4, 80: 4, 120: 4, 160: 4, 48: 8, 96: 16}
                                m3 = {30: 1, 60: 1, 120: 1, 150: 1, 36: 3, 126: 3, 162: 9}
                                ov = [(75, 42, 1050), (75, 126, 3150)]
                                if a45 == 2:
                                    ov += [(45, 42, 630), (45, 126, 630)]
                                if r72 is not None:
                                    rows.append(r72); m2[72] = m2_72; m3[72] = m3_72
                                if mode4 not in (84, 'two_h3'):
                                    rows.append((84, 0, 2)); m2[84] = 2; m3[84] = 3
                                    ov.append((75, 84, 2100))
                                    if a45 == 2: ov.append((45, 84, 1260))
                                if mode4 not in (144, 'two_h3'):
                                    rows.append((144, 2, 4)); m2[144] = 4; m3[144] = 3
                                    # 72 | 144 => 72 and 144 MUST be disjoint (diff mod 8 or diff mod 9)!
                                if mode4 not in (168, 'two_h3'):
                                    rows.append((168, 0, 2)); m2[168] = 2; m3[168] = 3
                                    ov.append((75, 168, 4200))
                                    if a45 == 2: ov.append((45, 168, 2520))
                                if h80 == 3: ov.append((80, 36, 720))
                                if h100 == 3: ov.append((100, 36, 900))
                                if h140 == 3: ov.append((140, 36, 1260))
                                if h160 == 3: ov.append((160, 36, 1440))
                                if a36 == 2:
                                    ov += [(75, 36, 900), (105, 36, 1260)]
                                if p90 == 'odd':
                                    rows.append((90, 1, 0)); m3[90] = 1
                                else:
                                    rows.append((90, 0, 6)); m3[90] = 9
                                    if r72 == (72, 0, 6):
                                        ov.append((72, 90, 360))
                                fee = eval_fee(price, rows, overlap_pairs=ov, max_2pow=m2, max_3pow=m3)
                                b = ((1 - beta) * (1 - v_cur) - fee - TAIL_ERR) / beta
                                assert b > B_EXCESS, f"36h3 combo {(h80,h100,a36,a45,p90,mode4,r72)}: S={float(1+b):.6f}"
                                if b < worst_h3:
                                    worst_h3 = b
    print(f"[3/3] case 30 (36 in h=3) ruled out across all allowed combinations: worst S > {float(1 + worst_h3):.6f} > B.")
    print("ALL ASSERTIONS PASSED.")


if __name__ == '__main__':
    main()
