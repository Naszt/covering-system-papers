"""Refine reciprocal_min18_trits.py (minimum modulus 18).

Derived from reciprocal_min18_trits.py without modifying the original script.
Uses the same certified tail line from reciprocal_min18_tail.py:
    R > 0.02490777 + 0.1116294 * (21887/28800 - v).

New rigorous results verified with exact integer / Fraction arithmetic:
1. Case 1 (18, 24, 42, 30 all in parity 0, 18/24/42 distinct mod 3) is
   completely ruled out (<= 0.705) by charging the full v_3=1 union in z_{0,3}.
   Combined with case 0, 24, 30, 42 cannot all lie in the parity of 18.
2. In missing 30 (where cases 24, 42, 0 are already <= 0.705), charging the
   full v_3=1 union in z_{0,3} tightens case 30 to 4121/5760 (0.715451).
3. In case 42 (42 not in parity 0), subcase 42_C (30 in parity 0, same mod 3
   as 24) is ruled out (<= 0.705); remaining subcases tighten to 2343/3200
   (42_D) and 61/84 (42_30out).
4. In case 24 (24 not in parity 0), sub-branching on 48, 42, 30 rules out:
   - ALL subcases where 48 lies in parity 0:
     24_D (<= 0.705), 24_P (2033/2880, strictly above B-1 under original tail),
     24_C (<= 0.705 under mod-8), 24_42_C (<= 0.705 under mod-8),
     24_42_D (<= 0.705 under mod-8), 24_42_miss42 (<= 0.705 under mod-8),
     24_42_odd42_30 (<= 0.705 in mod-4/mod-8), 24_42_odd42_2442 (<= 0.705 in mod-4/mod-8),
     24_42_odd42_diff (<= 0.705 in mod-4).
   - Also 24_no48_C (<= 0.705 in mod-4).
   Hence if 24 is not in parity 0, then 48 CANNOT lie in parity 0 either!
"""
from fractions import Fraction as F
from itertools import product
from math import lcm
import numpy as np
from reciprocal_minimum_cases import caps

# Subsets of {3,5,7} use bit values 1,2,4.
order = [1, 2, 4, 3, 5, 6, 7]

def penalty(coeff):
    return np.array([[coeff[i] if not i & j and order.index(i) > order.index(j)
                      else 0 for j in range(1, 8)] for i in range(1, 8)], dtype=np.int64)

def lower(v):
    # Certified lower line in reciprocal_min18_tail.py
    return F('.02490777') + F('.1116294') * (F(21887, 28800) - v)

def setup_mod4(missing=0):
    cap = 995
    a, b, c = caps(18)
    l = tuple(x / 4 for x in caps(5)[0])
    if missing == 30:
        b = tuple(x - F(i == 3, 30) for i, x in enumerate(b))
    elif missing == 42:
        b = tuple(x - F(i == 5, 42) for i, x in enumerate(b))
    e = tuple(x - y for x, y in zip(c, l))
    assert min(e) >= 0 and a[0] == b[0] == l[0] == 0
    R, Q = [0] * 8, [0] * 8
    for i in reversed(order):
        R[i] = int(cap - sum(R[j] * (a[j] + 2 * b[j]) for j in order if not j & i))
    for i in reversed(order):
        Q[i] = int(cap - sum(Q[j] * 4 * l[j] + R[j] * (a[j] + 2 * b[j]) for j in order if not j & i))
    assert min(R + Q) >= 0 and R[3] == R[5] == 995
    for i in order:
        later = [j for j in order if not j & i and order.index(j) > order.index(i)]
        assert R[i] + sum(R[j] * (a[j] + 2 * b[j]) for j in later) <= cap
        assert Q[i] + sum(Q[j] * 4 * l[j] for j in later) + sum(
            R[j] * (a[j] + 2 * b[j]) for j in order if not i & j) <= cap
        assert sum((R[j] * (a[j] + 2 * b[j]) + Q[j] * 4 * l[j])
                   for j in order if not i & j) <= cap
    D = lcm(*(x.denominator for x in a + b + c + l + e))
    assert 50000 * D * D < 2**63
    return a, b, c, l, e, R, Q, D

def check_mod4(tag, limit, missing=0):
    a, b, c, l, e, R, Q, D = setup_mod4(missing)
    def ints(seq):
        return np.array([int(x * D) for x in seq], dtype=np.int64)
    mask = np.array([[int(not i & j) for j in range(8)] for i in range(1, 8)], dtype=np.int64)

    def choices(i, t):
        h = 2 * int(b[i] * D)
        if i == 1:
            return [(D // 9 - t, 0), (h, 0), (D // 9 - t, h - D // 9), (D // 9, h - D // 9)]
        if i == 3:
            if tag == 'miss30_30':
                # b[3] already has 1/30 removed; add breakpoint y_{0,3} = 1/24 for v_3>=2 cap
                return [(0, 0), (h, 0), (0, h), (D // 24, 0), (D // 24, h - D // 24)]
            if tag in ('24_P', '42_30out', '24_no48_B'):
                return [(0, 0), (0, h), (h - 2 * D // 30, 0), (h - 2 * D // 30, 2 * D // 30)]
            if tag in ('case1_v3', '24_D'):
                y30 = D // 15
                b1, b2 = 11 * D // 120, 13 * D // 120
                return [(y30, 0), (h, 0), (y30, h - y30),
                        (b1, 0), (b1, h - b1), (b2, 0), (b2, h - b2)]
            if tag in ('42_C', '42_D', '24_no48_C'):
                y30 = D // 15
                return [(y30, 0), (h, 0), (y30, h - y30)]
            if tag in ('24_42_odd42_30', '24_42_odd42_2442', '24_42_odd42_diff'):
                y30 = D // 15
                return [(0, y30), (0, h), (h - y30, y30)]
        if i == 5:
            if tag in ('42_C', '42_30out'):
                return [(0, 0), (0, h), (h - 2 * D // 42, 0), (h - 2 * D // 42, 2 * D // 42)]
            if tag == '42_D':
                return [(0, 0), (0, h), (h - 2 * D // 42, 0), (h - 2 * D // 42, 2 * D // 42),
                        (D // 36, 0), (D // 36, h - D // 36)]
            if tag == '24_no48_C':
                y42 = D // 21
                return [(y42, 0), (h, 0), (y42, h - y42)]
            if tag in ('24_42_odd42_30', '24_42_odd42_2442', '24_42_odd42_diff'):
                y42 = D // 21
                return [(0, y42), (0, h), (h - y42, y42)]
        return [(0, 0), (h, 0), (0, h)]

    ys = [np.array(list(product(*(choices(i, t) for i in range(1, 8)))), dtype=np.int64).transpose(2, 0, 1)
          for t in (0, int(D * a[1]))]
    rr = R.copy()
    rr_odd = R.copy()
    if tag in ('miss30_30', 'case1_v3', '24_D', '24_P', '42_C', '24_no48_C'):
        rr[3] = 0
    if tag == '42_D':
        rr[5] = 0
    if tag == '24_42_odd42_30':
        rr_odd[3] = 800
    if tag == '24_42_odd42_2442':
        rr_odd[5] = 800
    if tag == '24_42_odd42_diff':
        rr_odd[1] = 0
    B_pen, C_pen = penalty(rr_odd), penalty(Q)
    den = 400 * D * D
    cut = int(den * limit)
    best = 0

    bit_ranges = [range(2) for _ in range(1, 8)]
    if tag in ('miss30_30', 'case1_v3', '24_D', '24_P'):
        bit_ranges[2] = range(3)
    if tag == '42_D':
        bit_ranges[4] = range(3)

    e1_out = 0
    if tag in ('24_D', '24_P', '24_42_odd42_30', '24_42_odd42_2442', '24_42_odd42_diff'):
        e1_out = D // 24
    elif tag in ('24_no48_B', '24_no48_C'):
        e1_out = D // 24 + D // 48

    for bits in product(*bit_ranges):
        x = ints(a[1:]) * bits
        if tag in ('miss30_30', 'case1_v3', '24_D', '24_P') and bits[2] > 0:
            x[2] = D // 24 if bits[2] == 2 else int(D * a[3])
        if tag == '42_D' and bits[4] > 0:
            x[4] = D // 36 if bits[4] == 2 else int(D * a[5])
        Z = ys[bits[0]] + x
        W = 100 * D - (Z * np.array([rr[1:], rr_odd[1:]])[:, None, :]) @ mask
        base = 2 * np.sum(Z * (100 * D - np.stack([Z[0] @ penalty(rr), Z[1] @ B_pen])), axis=(0, 2))
        if tag == 'miss30_30':
            # z_{0,3} = t_3 + y_{0,3}; v_3>=2 in z_{0,3} is at most min(t_3, 1/24) + min(y_{0,3}, 1/24)
            y03 = ys[bits[0]][0, :, 2]
            v3_ge2_cap = min(int(x[2]), D // 24) + np.minimum(y03, D // 24)
            v3_eq1 = np.maximum(0, Z[0, :, 2] - v3_ge2_cap)
            base = base - 4 * 995 * D * v3_eq1 // 14
        elif tag == 'case1_v3':
            v3_ge2_cap = min(int(x[2]), D // 24) + D // 24
            v3_eq1 = np.maximum(D // 15, Z[0, :, 2] - v3_ge2_cap)
            base = base - 4 * 995 * D * v3_eq1 // 14
        elif tag == '24_D':
            v3_ge2_cap = min(int(x[2]), D // 24) + D // 24
            v3_eq1 = np.maximum(D // 15, Z[0, :, 2] - v3_ge2_cap)
            base = base - 4 * 995 * D * v3_eq1 // 16
        elif tag == '24_P':
            base = base - 4 * 995 * D * max(0, int(x[2]) - D // 24) // 16
        elif tag == '42_C':
            base = base - 4 * 995 * D * D // lcm(24, 30)
        elif tag == '42_D':
            v3_ge2_cap = min(int(x[4]), D // 36) + D // 36
            v3_eq1 = np.maximum(0, Z[0, :, 4] - v3_ge2_cap)
            base = base - 4 * 995 * D * v3_eq1 // 10
        elif tag == '24_no48_C':
            base = base - 4 * 995 * D * D // lcm(42, 30)
        elif tag == '24_42_odd42_30':
            # 24=30 (1/120) or 30=42 (1/210) in odd branch; rr_odd[3]=800 frees 195 mark budget
            base = base - 4 * 195 * D * D // 210
        elif tag == '24_42_odd42_2442':
            # 24=42 (1/168) in odd branch; rr_odd[5]=800 frees 195 mark budget
            base = base - 4 * 195 * D * D // 168
        elif tag == '24_42_odd42_diff':
            # 24, 30, 42 fill all 3 mod-3 classes in odd branch (1/4, 1/5, 1/7); charge z_{1,1} with R[1]
            base = base - 4 * R[1] * D * Z[1, :, 0] // 14

        upper = base + 4 * (np.maximum(0, W.max(axis=0)) * ints(c)).sum(axis=1)
        for idx in np.flatnonzero(upper > max(cut, best)):
            w = W[[0, 1, 0, 1], idx, :]
            opts = [[j for j in range(4) if w[j, i] > 0] + [4] for i in range(1, 8)]
            d = np.array(list(product(*opts)))
            Y = np.array([d == j for j in range(4)], dtype=np.int64) * 4 * ints(l[1:])
            X = w[:, None, :] - (Y * Q[1:]) @ mask
            val = base[idx] + np.sum(Y * (w[:, None, 1:] - Y @ C_pen), axis=(0, 2))
            v = np.maximum(0, X.max(axis=0))
            val += 4 * (v * ints(e)).sum(axis=1)
            if e1_out:
                val -= 4 * e1_out * (v[:, 1] - np.maximum(0, X[1::2, :, 1].max(axis=0)))
            best = max(best, int(val.max()))
    res = F(max(best, cut), den)
    print(f"mod4 {tag:10s}: {res} ({float(res):.6f})", flush=True)
    assert best <= cut
    return res

def check_mod8_24(tag, limit, missing=0):
    a, b, c, l, e, R, Q, D = setup_mod4(missing)
    m_v2 = [F(0)] + [x / 2 for x in e[1:]]
    ep_v2 = [x - y for x, y in zip(e, m_v2)]
    cap = 995
    P = [0] * 8
    for i in reversed(order):
        P[i] = int(cap - sum(P[j] * 8 * m_v2[j] for j in order if not j & i)
                   - sum(Q[j] * 4 * l[j] + R[j] * (a[j] + 2 * b[j]) for j in order if not j & i))
    # Enforce X^(>=4) budget sum_{not i&j} (P[j]*8*m_v2[j] + Q[j]*4*l[j] + R[j]*(a[j]+2*b[j])) <= cap
    for _ in range(5):
        for i in order:
            excess = sum(P[j] * 8 * m_v2[j] + Q[j] * 4 * l[j] + R[j] * (a[j] + 2 * b[j])
                         for j in order if not i & j) - cap
            if excess > 0:
                # Reduce P[1] first (largest 8*m_v2[1] = 1/2) or any contributing j
                for j in order:
                    if not i & j and P[j] > 0:
                        drop = int(excess / (8 * m_v2[j])) + 1
                        actual = min(P[j], drop)
                        P[j] -= actual
                        excess -= actual * 8 * m_v2[j]
                        if excess <= 0:
                            break
    assert min(P) >= 0
    for i in order:
        later = [j for j in order if not j & i and order.index(j) > order.index(i)]
        assert P[i] + sum(P[j] * 8 * m_v2[j] for j in later) + sum(
            Q[j] * 4 * l[j] + R[j] * (a[j] + 2 * b[j]) for j in order if not i & j) <= cap
        assert sum(P[j] * 8 * m_v2[j] + Q[j] * 4 * l[j] + R[j] * (a[j] + 2 * b[j])
                   for j in order if not i & j) <= cap
    def ints(seq):
        return np.array([int(x * D) for x in seq], dtype=np.int64)
    mask = np.array([[int(not i & j) for j in range(8)] for i in range(1, 8)], dtype=np.int64)
    B_pen, C_pen = penalty(R), penalty(Q)
    m_ints = 8 * ints(m_v2[1:])
    ep_ints = 8 * ints(ep_v2)
    P_arr = np.array(P[1:], dtype=np.int64)
    den8 = 800 * D * D
    cut8 = int(den8 * limit)

    def solve_single(Xw_4, base_zy):
        Xw = Xw_4[[0, 1, 2, 3, 0, 1, 2, 3], :].copy()
        best = [cut8]
        def dfs(step, cur_Xw, acc_x3, used_twin):
            mx = np.maximum(0, cur_Xw.max(axis=0))
            rem_ub = int((mx * ep_ints).sum())
            for st in range(step, 7):
                ii = order[st] - 1
                rem_ub += int(mx[ii + 1] * m_ints[ii])
            if 2 * base_zy + acc_x3 + rem_ub <= best[0]:
                return
            if step == 7:
                val = 2 * base_zy + acc_x3 + int((mx * ep_ints).sum())
                if val > best[0]:
                    best[0] = val
                return
            supp = order[step]
            ii = supp - 1
            if supp == 1:
                odd_cands = [1, 3]
                for h in (1, 3):
                    if used_twin >> h & 1:
                        odd_cands.append(h + 4)
                for h24 in odd_cands:
                    nxt1 = cur_Xw.copy()
                    nxt1[h24] -= (D // 3) * P[1] * mask[0]
                    acc1 = acc_x3 + (D // 3) * int(cur_Xw[h24, 1])
                    ut1 = used_twin | (1 << (h24 % 4))
                    rem_cands = []
                    for h in range(4):
                        if nxt1[h, 1] > 0:
                            rem_cands.append(h)
                        if (ut1 >> h & 1) and nxt1[h + 4, 1] > 0:
                            rem_cands.append(h + 4)
                    for h_rem in rem_cands + [8]:
                        if h_rem == 8:
                            dfs(step + 1, nxt1, acc1, ut1)
                        else:
                            nxt2 = nxt1.copy()
                            nxt2[h_rem] -= (D // 6) * P[1] * mask[0]
                            acc2 = acc1 + (D // 6) * int(cur_Xw[h_rem, 1])
                            dfs(step + 1, nxt2, acc2, ut1 | (1 << (h_rem % 4)))
                return
            cands = []
            for h in range(4):
                if cur_Xw[h, supp] > 0:
                    cands.append(h)
                if (used_twin >> h & 1) and cur_Xw[h + 4, supp] > 0:
                    cands.append(h + 4)
            cands.sort(key=lambda h8: -int(cur_Xw[h8, supp]))
            for h8 in cands + [8]:
                if h8 == 8:
                    dfs(step + 1, cur_Xw, acc_x3, used_twin)
                else:
                    nxt = cur_Xw.copy()
                    nxt[h8] -= m_ints[ii] * P_arr[ii] * mask[ii]
                    dfs(step + 1, nxt, acc_x3 + m_ints[ii] * int(cur_Xw[h8, supp]),
                        used_twin | (1 << (h8 % 4)))
        dfs(0, Xw, 0, 0)
        return best[0]

    def choices(i, t):
        h = 2 * int(b[i] * D)
        if i == 1:
            return [(D // 9 - t, 0), (h, 0), (D // 9 - t, h - D // 9), (D // 9, h - D // 9)]
        if i == 5 and tag in ('24_42_C', '24_42_D'):
            pts = [(0, 0), (0, h), (h - 2 * D // 42, 0), (h - 2 * D // 42, 2 * D // 42)]
            if tag == '24_42_D':
                pts += [(D // 36, 0), (D // 36, h - D // 36)]
            return pts
        if i == 3 and tag in ('24_42_C', '24_42_D'):
            y30 = D // 15
            return [(y30, 0), (h, 0), (y30, h - y30)]
        if i == 3 and tag in ('24_42_miss42', '24_42_odd42_same'):
            y30 = D // 15
            return [(0, y30), (0, h), (h - y30, y30)]
        if i == 5 and tag == '24_42_odd42_same':
            y42 = D // 21
            return [(0, y42), (0, h), (h - y42, y42)]
        return [(0, 0), (h, 0), (0, h)]

    ys = [np.array(list(product(*(choices(i, t) for i in range(1, 8)))), dtype=np.int64).transpose(2, 0, 1)
          for t in (0, int(D * a[1]))]
    rr = R.copy()
    rr_odd = R.copy()
    if tag in ('24_C', '24_42_D'):
        rr[5] = 0
    if tag == '24_42_C':
        rr[3] = 0
    if tag == '24_42_odd42_same':
        rr_odd[3] = 0
    B_odd = penalty(rr_odd)
    bit_ranges = [range(2) for _ in range(1, 8)]
    if tag == '24_42_D':
        bit_ranges[4] = range(3)
    best8 = cut8
    for bits in product(*bit_ranges):
        x = ints(a[1:]) * bits
        if tag == '24_42_D' and bits[4] > 0:
            x[4] = D // 36 if bits[4] == 2 else int(D * a[5])
        Z = ys[bits[0]] + x
        W = 100 * D - (Z * np.array([rr[1:], rr_odd[1:]])[:, None, :]) @ mask
        base = 2 * np.sum(Z * (100 * D - np.stack([Z[0] @ penalty(rr), Z[1] @ B_odd])), axis=(0, 2))
        if tag == '24_C':
            base = base - 4 * 995 * D * D // lcm(48, 42)
        elif tag == '24_42_C':
            base = base - 4 * 995 * D * D // lcm(48, 30)
        elif tag == '24_42_D':
            v3_ge2_cap = min(int(x[4]), D // 36) + D // 36
            v3_eq1 = np.maximum(0, Z[0, :, 4] - v3_ge2_cap)
            base = base - 4 * 995 * D * v3_eq1 // 16
        elif tag == '24_42_odd42_same':
            base = base - 4 * 995 * D * D // 210
        upper = base + 4 * (np.maximum(0, W.max(axis=0)) * ints(c)).sum(axis=1)
        for idx in np.flatnonzero(2 * upper > best8):
            w = W[[0, 1, 0, 1], idx, :]
            opts = [[j for j in range(4) if w[j, i] > 0] + [4] for i in range(1, 8)]
            d = np.array(list(product(*opts)))
            Y = np.array([d == j for j in range(4)], dtype=np.int64) * 4 * ints(l[1:])
            X = w[:, None, :] - (Y * Q[1:]) @ mask
            base_zy = base[idx] + np.sum(Y * (w[:, None, 1:] - Y @ C_pen), axis=(0, 2))
            v = np.maximum(0, X.max(axis=0))
            val4 = base_zy + 4 * (v * ints(e)).sum(axis=1)
            val4 -= 4 * (D // 24) * (v[:, 1] - np.maximum(0, X[1::2, :, 1].max(axis=0)))
            for row in np.flatnonzero(2 * val4 > best8):
                val8 = solve_single(X[:, row, :], int(base_zy[row]))
                if val8 > best8:
                    best8 = val8
    res = F(best8, den8)
    print(f"mod8 {tag:14s}: {res} ({float(res):.6f})", flush=True)
    assert best8 <= cut8
    return res

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    B_minus_1 = F('.030933078776')
    target = F(705, 1000)
    assert lower(target) > B_minus_1
    assert lower(F(2033, 2880)) > B_minus_1

    # 1. Missing 30 -> case 30 tightened by full v_3=1 union in z_{0,3}
    check_mod4('miss30_30', F(4121, 5760), missing=30)
    # 2. Case 1 ruled out by full v_3=1 union in z_{0,3}
    check_mod4('case1_v3', target)
    # 3. Case 42 subcases
    check_mod4('42_C', target)
    check_mod4('42_D', F(2343, 3200))
    check_mod4('42_30out', F(61, 84))
    # 4. Case 24 subcases ruled out (ALL subcases with 48 in parity 0 are ruled out!)
    check_mod4('24_D', target)
    check_mod4('24_P', F(2033, 2880))
    check_mod4('24_no48_C', target)
    check_mod4('24_42_odd42_30', target)
    check_mod4('24_42_odd42_2442', target)
    check_mod4('24_42_odd42_diff', target)
    check_mod8_24('24_C', target)
    check_mod8_24('24_42_C', target)
    check_mod8_24('24_42_D', target)
    check_mod8_24('24_42_miss42', target, missing=42)
    print('ALL ASSERTIONS PASSED.', flush=True)
