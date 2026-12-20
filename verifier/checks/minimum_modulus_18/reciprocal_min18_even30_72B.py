"""Supplement to even30_nine, 36 and 72 on distinct children of B, no 28.
Capacity code from even30_nine, also allowing removal of 126 from b[5].
The original (larger) breakpoint remains an upper bound after removal.
"""

from fractions import Fraction as F
from itertools import product
from math import lcm
import numpy as np
from reciprocal_minimum_cases import caps
from reciprocal_min18_with20_prune import ORDER, penalty


def check_branch(cap, tag, limit, omit=0, fix_extra=(), force_odd_b=None, filled=True, odd50=False):
    """Exact integer vertex check for case30, 42_30out_miss42, 42_D_miss42."""
    assert tag=='42_D_miss42' and omit in (0,50,75,105,126)
    assert not odd50 or not omit
    assert not filled
    assert ORDER.index(3)<ORDER.index(5)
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
        if i == 2 and odd50:
            z=2*D//50
            return [(0,z),(h-z,z),(0,h)]
        if i == 6:
            z=2*D//70
            return [(0,z),(h-z,z),(0,h)]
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
                bp = D // 36 - filled*(D // 54)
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
    fx = [(20, 2, 1), (24, 1, 0)] + list(fix_extra) + ([(28,4,-1)] if tag=="case30" else [])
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
            v3_ge2_cap = min(int(x[4]), D // 36) + np.minimum(y05, D // 36 - filled*(D // 54))
            v3_eq1 = np.maximum(0, Z[0, :, 4] - v3_ge2_cap)
            base = base - 4 * cap * D * v3_eq1 // 10
        w4 = W[[0, 1, 0, 1], :, :]
        w_after_yp = w4 - ((yp * Q[1:]) @ mask)[:, None, :]
        fix_val = (
            np.sum(yp[:, None, :] * (w4[:, :, 1:] - (yp @ C_pen)[:, None, :]), axis=(0, 2))
            + np.sum(xp[:, None, :] * w_after_yp, axis=(0, 2))
        )
        Y = w4[:,:,1:] - (yp@(C_pen+C_pen.T)+xp@mask.T*Q[1:])[:,None,:]
        upper = base+fix_val+np.maximum(0,Y.max(axis=0))@L+np.maximum(0,w_after_yp.max(axis=0))@E
        for idx in np.flatnonzero(upper > max(cut, best)):
            w = w4[:, idx, :]
            opts = [[j for j in range(4) if Y[j, idx, i-1] > 0 and L[i - 1] > 0] + [4] for i in range(1, 8)]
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

    assert best<=cut,(cap,omit,float(F(best,den)),limit)


from reciprocal_min18_even_dual import *
from itertools import combinations
from math import lcm
def bound(extra=(),hx={},tr={},odd=(),even=(),depth={},k=9,fl={}):
 rows=(18,20,24,30,36,40,45,48,54,60,70,72,80,84,90,100)+extra
 b={18:0,20:1,24:0,30:0,36:0,40:1,54:0,70:1,80:1,100:1,**{m:1 for m in odd},**{m:0 for m in even},**hx}
 bd={m:2 if m in b else 1 for m in rows}
 bd.update({20:4,24:8,**{m:4 for m in hx},**depth})
 tr={18:0,24:1,30:2,54:0,**tr}
 ov=[]
 for x,y in combinations(rows,2):
  if (b.get(x,0)-b.get(y,0))%min(bd[x],bd[y]):continue
  if x in tr and y in tr and tr[x]!=tr[y]:continue
  if lcm(x,y)>k*max(x,y):ov.append((x,y,lcm(x,y)))
 return profile([(m,b.get(m,0),tr.get(m,0)) for m in rows],ov,bd,{m:3 if m in tr else 1 for m in rows},fl)


def main():
    fx=[(28,4,-1),(36,1,2),(72,1,2),(48,1,0),(84,5,3)]
    h={36:2,72:2,84:3,48:4}
    t={36:1,72:1,45:2,48:1}
    v,k=line(bound((),h,t,depth={48:8},k=9),old=True)
    print(float(v),float(k),flush=True)
    assert v>F('.71447') and k>F('8.51')
    def cap(p,z,m=0,x=()):
        check_branch(p,'42_D_miss42',F(z),m,fx+list(x),filled=False)
    for m in (75,105,126):cap(951,'.71447',m)
    for m in (40,80,100):cap(951,'.71447',x=[(m,2,3)])
    for j in (-1,1,3):cap(951,'.71447',x=[(96,1,j)])
    cap(951,'.71447',50,[(56,4,-1)])
    cap(849,'.72200',50)
    cap(850,'.72400')
    h.update({40:1,80:1,100:1,96:12,56:3})
    t.update({75:2,105:2,96:1,126:0})
    f={5:F(1,21),15:F(1,8),18:F(1,7),20:F(1,21),9:(F(1,7)+F(195,1000))/2,10:F(1,15)}
    for m,z,l in [(56,'.72516','7.49'),(50,'.72598','7.50')]:
        pr=bound((75,96,105,126,m),h,t,odd=(50,),even=(126,),depth={48:16,96:16,40:8},k=8,fl=f)
        v,k=line(pr)
        print(m,float(v),float(k),flush=True)
        assert v>F(z) and k>F(l)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    main()
