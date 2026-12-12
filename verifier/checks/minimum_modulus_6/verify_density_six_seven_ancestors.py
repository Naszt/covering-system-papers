"""Recover seven-adic ancestors in three small-prime rows of the tail.

Head labels are computed after omitting every term with 11 or primes >31.
Tags keep fixed vs deeper exponents of outer primes and two small flags.
"""
from fractions import Fraction as F
from functools import lru_cache
from typing import NamedTuple

from verify_density_six_mixed import SCALE, LIMIT
from verify_density_six_descendants import heads
from verify_density_six_alternating import target, transfer
from verify_density_six_levels import CORE, mass


class Label(NamedTuple):
    primes: frozenset = frozenset()
    once: frozenset = frozenset()
    twice: frozenset = frozenset()
    z: int = -1    # 0 = no ternary digit, 1 = positive ternary depth
    y: int = -1    # 0,1,2 = no 7, one 7, or at least two


def attach(s, p, mode):
    # mode 'one': append a fixed digit; 'many': at least two;
    # 'arrow': at least one. A single fixed digit kills no existing power.
    assert p >= 13
    if p in s.primes:
        assert mode == "one"
        return s._replace(once=s.once-{p}, twice=s.twice|{p})
    return s._replace(primes=s.primes|{p},
                      once=s.once|({p} if mode == "one" else set()),
                      twice=s.twice|({p} if mode == "many" else set()))


def labels_at(tags, p, d, depth):
    if p == 3:
        return {s._replace(z=int(d != 0)) for s in tags}
    if p == 7:
        y = depth+1 if d is None else d
        return {s._replace(y=min(2,y)) for s in tags}
    if d == 0 or p in (2,5):
        return tags
    if p == 11 or p > 31:
        return set()
    assert d is None and depth == 0
    return {attach(s,p,"arrow") for s in tags}


def oracle(core, depths):
    """Same tie order as the mixed-axis construction, with a smaller trace."""
    @lru_cache(None)
    def basic(axes):
        if not axes:
            return [(0, ()), (SCALE, ())]
        out = [(float("inf"), None)]*(LIMIT+1)
        for p in axes:
            old = basic(tuple(t for t in axes if t != p))
            d = depths.get(p, 0)
            bands = [(1,p**i,d-i) for i in range(d+1)] + [(p-1,1,None)]
            cur = [(0, ())]
            for step, factor, power in bands:
                end = min(LIMIT, len(cur)-1+(len(old)-1)//step)
                nex = [(float("inf"),None)]*(end+1)
                for j in range(min(end,(len(old)-1)//step)+1):
                    cost = old[step*j][0]*factor
                    assert cost % step == 0
                    for i in range(min(len(cur),end-j+1)):
                        val = cur[i][0]+cost//step
                        if val < nex[i+j][0]:
                            nex[i+j] = val, cur[i][1]+((power,step*j,factor,step),)
                cur = nex
            for i, (v, parts) in enumerate(cur):
                if v < out[i][0]:
                    out[i] = v, (p,parts)
        return [v for v in out if v[1] is not None]

    def mixed(h):
        return core+tuple(p for p in h if p <= 31)

    @lru_cache(None)
    def free(h,k):
        old = basic(mixed(h))
        best = (old[k][0] if k < len(old) else float("inf"), None)
        if k:
            for p in h:
                t = tuple(i for i in h if i != p)
                for j in range(1,min(k,LIMIT//(p-1))+1):
                    a = free(t,(p-1)*j)[0]
                    if a == float("inf"):
                        continue
                    assert a%(p-1) == 0
                    value = free(t,k-j)[0] + a//(p-1)
                    if value < best[0]:
                        best = value, (p, ((0,k-j,1,1),(None,(p-1)*j,1,p-1)))
        return best

    @lru_cache(None)
    def yield_rows(axes, k, outer):
        if not k:
            return F(0), set()
        if outer:
            value, plan = free(axes,k)
            if plan is None:
                return yield_rows(mixed(axes),k,False)
        elif not axes:
            assert k == 1
            return F(1), {Label()}
        else:
            value, plan = basic(axes)[k]
        p, parts = plan
        rest = tuple(i for i in axes if i != p)
        total, tags = F(0),set()
        assert sum(n//step for _,n,_,step in parts) == k
        for d, n, factor, step in parts:
            rate, labels = yield_rows(rest,n,outer)
            total += rate*factor/step
            tags.update(labels_at(labels,p,d,depths.get(p,0)))
        assert total*SCALE == value
        return total,tags

    def run(h,k):
        assert not set(h).intersection(core)
        return yield_rows(h,k,True)
    return run


def head_tags(new):
    pool = set()
    for name,d,core,q,h,plan,_ in heads():
        # The pure direct batches of top17/19 have been replaced with
        # expressions all containing 11. The 29 under 11^2 lacks 13,17,19.
        if q > 31 or name == "tail29":
            continue
        run = oracle(core,d)

        def visit(t,helpers,children,root=False):
            if t > 31:
                return set()
            tags = set()
            if not (root and name in ("top17","top19")):
                rest = tuple(p for p in helpers if p not in children)
                if new and q in (17,19) and t in plan and not root:
                    from verify_density_six_levels import U, Axis, ROOT, construct
                    small = tuple(p for p in rest if p<=31)
                    T = U | {11: Axis((8 if q==17 else 7,))}
                    batch = construct(T,(),t-1-len(children),core=core+small)
                    direct = set()
                    for f in batch:
                        for a in f:
                            if a[11] != ROOT:
                                continue
                            extras = frozenset(p for p in small if a[p]!=ROOT)
                            direct.add(Label(primes=extras,z=int(a[3]!=ROOT),y=min(a[7].depths()[0],2)))
                    rest = small
                    tags.update(attach(s,t,"one") for s in direct)
                elif children:
                    _, direct = run(rest,t-1-len(children))
                    tags.update(attach(s,t,"one") for s in direct)
                _, deepest = run(rest,t-1)
                tags.update(attach(s,t,"many" if children else "arrow") for s in deepest)
            available = set(helpers)
            for p, child in children.items():
                available.remove(p)
                sub = visit(p,tuple(sorted(available|{t})),dict.fromkeys(child,()))
                tags.update(attach(s,t,"one") for s in sub)
            return tags

        row = visit(q,h,plan,True)
        if name.startswith("pair") or name == "inside17":
            p = 17 if name == "inside17" else 13
            row = {attach(s,p,"one") for s in row}
        print(name,len(row), flush=True)
        pool.update(row)
    return pool


def tail(q,d,m,helpers,plan,split):
    t = target(d,m)
    depth = {p:len(a.word) for p,a in t.items()}
    assert depth[7] == d
    run = oracle(CORE,depth)
    shifted = oracle(CORE,depth|{7:0})

    def assemble(p,h,children,path):
        assert set(children) <= set(h)
        assert max(h+(p,)) <= 31
        rest = tuple(i for i in h if i not in children and not (path == (19,31) and i == 29))
        rate, tags = run(rest,p-1)
        if not children and path not in split:
            return rate/(p-1), {attach(s,p,"arrow") for s in tags}
        a, direct = run(rest,p-1-len(children))
        if path == (19,31):
            # A final direct slot uses an extra 29-arrow only after
            # prefixing both 7 digits, where v7 >= 2 suffices.
            assert rest == (19,23) and p == 31 and not children
            a,direct = run(rest,29)
            extra,deep = shifted(rest,28)
            a += extra/28
            direct = direct | {attach(s._replace(y=2),29,"arrow") for s in deep}
        labels = {attach(s,p,"one") for s in direct}
        if path in split:
            assert not children and d == 2
            rate, tags = shifted(h,p-1)
            tags = {s._replace(y=2) for s in tags}
        labels.update(attach(s,p,"many") for s in tags)
        value = a + rate/(p-1)
        available = set(h)
        for u, child in children.items():
            available.remove(u)
            v, sub = assemble(u,tuple(sorted(available|{p})),
                              dict.fromkeys(child,()),path+(u,))
            value += v
            labels.update(attach(s,p,"one") for s in sub)
        return value/p,labels
    cost, tags = assemble(q,helpers,plan,(q,))
    assert all(min(s.primes)==q and s.z>=0 and s.y>=0 for s in tags)
    return cost,tags,mass(t)


def main():
    transfer()
    # Both the 109-prime head and the repacked second-level variant.
    pool = head_tags(True) | head_tags(False)
    gain = F(0)
    for args,old in [
        ((13,2,0,(17,19,23,29),{19:(29,23),17:(29,23)},{(13,17,23)}),F(114573373259,53635405824)),
        ((17,3,0,(19,23,29),{23:(29,),19:(29,)},set()),F(914299,323136)),
        ((19,2,1,(23,29,31),{31:(),29:(),23:()},{(19,29),(19,31)}),F(530148409,160592256)),
    ]:
        cost,tags,w = tail(*args)
        print(args[0],cost,float(cost),w,len(tags),flush=True)
        gain += (old-cost)*w
        hits = [(s,t) for s in pool for t in tags if s.primes == t.primes
                and s.z == t.z and s.y == t.y]
        bad = [(s,t) for s,t in hits if not s.once.intersection(t.twice)
               and not s.twice.intersection(t.once)]
        assert not bad
        q = args[0]
        assert (cost,w,len(tags)) == {
            13:(F(2629215069197,1233614333952), F(1,2940), 121),
            17:(F(4948389379,1757285376), F(1,20580), 53),
            19:(F(31329299149,9740269440), F(1,26460), 40),
        }[q]
        assert len(hits) == {13:2,17:0,19:4}[q]
        for s,t in hits:
            p = max(s.primes)
            assert p in s.twice and p in t.once
        print("common supports", sorted({tuple(sorted(s.primes)) for s,t in hits}))
    assert gain == F(2827763686856221,513531380485489766400)
    assert gain > F(5506506,10**12)
    print("gain",gain,float(gain))
    after_nine = F(
        44776397274110627451210557669905917054025571205637115405645012845089336839662238401,
        43431166258955839461704811818337853445515689131106058521410215604457213788160000000)
    bound = after_nine-gain
    assert bound == F(
        313433106840896305164794915296584919576787968046255005991170680428436693308598868807,
        304018163812690876231933682728364974118609823917742409649871509231200496517120000000)
    assert bound < F(1030968357,10**9)
    print("bound",bound,float(bound))
    return after_nine,bound


if __name__ == "__main__":
    start_cost, end_cost = main()
